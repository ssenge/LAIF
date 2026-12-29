// Binary64 row-vector transformer. Compile without contraction or fast-math.
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    int width, keys, values, shared, used, group, axis;
    const double *up, *down, *q, *k, *v, *o;
    const int *inputs, *offsets, *indices;
    const double *weights, *levels, *prefix;
    double mass;
} Layer;

static void project(const double *x, const double *w, double *out, int a, int b) {
    memset(out, 0, b*sizeof(double));
    for (int i=0; i<a; ++i)
        for (int j=0; j<b; ++j) out[j] += x[i]*w[i*b+j];
}

static int all_finite(const double *x, int d) {
    int ok=1;
    for (int j=0; j<d; ++j) ok &= !!isfinite(x[j]);
    return ok;
}

int decode(const double *h, int n, int d, const double *w, int m, int *ids,
           const int *cols, int used) {
    double *out=malloc(m*sizeof(double));
    if (!out) return 0;
    for (int i=0; i<n; ++i, h+=d) {
        if (all_finite(h,d)) {
            memset(out,0,m*sizeof(double));
            for (int t=0; t<used; ++t) {
                int k=cols[t];
                for (int j=0; j<m; ++j) out[j] += h[k]*w[k*m+j];
            }
        } else project(h,w,out,d,m);
        int best=0;
        for (int j=1; j<m && !isnan(out[best]); ++j)
            if (out[j]>out[best] || isnan(out[j])) best=j;
        ids[i]=best;
    }
    free(out);
    return 1;
}

static double dot(const double *a, const double *b, int d) {
    double s = 0;
    for (int i=0; i<d; ++i) s += a[i]*b[i];
    return s;
}

// q=k=0. Visit every row and sum V projections in token order.
static int uniform_head(const Layer *l, double *h, int n, int d, double *out) {
    double *num=calloc((size_t)l->values+1,sizeof(double));
    if (!num) return -1;
    for (int i=0; i<n; ++i) {
        const double *x=h+i*d;
        if (!all_finite(x,d)) { free(num); return 0; }
        const int *p=l->offsets+2*l->width;
        for (int j=0; j<l->values; ++j,p+=2) {
            double z=0;
            for (int t=p[0]; t<p[1]; ++t) z += x[l->indices[t]]*l->weights[t];
            num[j] += z;
        }
    }
    memset(out,0,d*sizeof(double));
    for (int j=0; j<l->values; ++j)
        for (int c=0; c<d; ++c) out[c] += num[j]*(l->o[j*d+c]/n);
    for (int i=0; i<n; ++i)
        for (int c=0; c<d; ++c) h[i*d+c] += out[c];
    free(num);
    return 1;
}

static int attention(const Layer *l, double *h, int n, int d, double *out) {
    if (l->shared==2) {
        int ok=uniform_head(l,h,n,d,out);
        if (ok) return ok>0;
    }
    int k = l->keys, v = l->values, rows = l->shared ? 1 : n;
    size_t nk = (size_t)n*k, nv = (size_t)n*v;
    double *buf = calloc(nk+nv+n+k+v+1, sizeof(double));
    if (!buf) return 0;
    double *keys=buf, *values=keys+nk, *scores=values+nv;
    double *q=scores+n, *num=q+k;
    for (int i=0; i<n; ++i) {
        project(h+i*d, l->k, keys+(size_t)i*k, d, k);
        project(h+i*d, l->v, values+(size_t)i*v, d, v);
    }
    for (int i=0; i<rows; ++i) {
        project(h+i*d, l->q, q, d, k);
        double peak = -INFINITY;
        for (int j=0; j<n; ++j) {
            scores[j] = dot(q, keys+(size_t)j*k, k);
            if (scores[j] > peak) peak = scores[j];
        }
        double denom = 0;
        for (int j=0; j<n; ++j) denom += (scores[j] = exp(scores[j]-peak));
        memset(num, 0, v*sizeof(double));
        for (int j=0; j<n; ++j) {
            double a = scores[j];
            for (int t=0; t<v; ++t) num[t] += a*values[(size_t)j*v+t];
        }
        if (rows == 1) {
            memset(out, 0, d*sizeof(double));
            for (int t=0; t<v; ++t)
                for (int c=0; c<d; ++c) out[c] += num[t]*(l->o[t*d+c]/denom);
            for (int j=0; j<n; ++j)
                for (int c=0; c<d; ++c) h[j*d+c] += out[c];
        } else {
            project(num, l->o, out, v, d);
            for (int c=0; c<d; ++c) h[i*d+c] += out[c]/denom;
        }
    }
    free(buf);
    return 1;
}

// Dense IEEE path if skipping a zero could suppress 0*Inf or 0*NaN.
static void dense_mlp(const Layer *l, double *x, int d, double *out) {
    memset(out, 0, d*sizeof(double));
    for (int j=0; j<l->width; ++j) {
        double z=0;
        for (int c=0; c<d; ++c) z += x[c]*l->up[c*l->width+j];
        if (z <= 0) z=0;
        for (int c=0; c<d; ++c) out[c] += z*l->down[j*d+c];
    }
    for (int c=0; c<d; ++c) x[c] += out[c];
}

static void sparse_mlp(const Layer *l, double *x, int d, double *out, int finite) {
    if (l->width > 4*d) {
        int i=0;
        while (i<l->used && x[l->inputs[i]] == 0) ++i;
        if (i == l->used) return;
    }
    if (!finite || !all_finite(x,d)) { dense_mlp(l,x,d,out); return; }
    memset(out, 0, d*sizeof(double));
    const int *p = l->offsets;
    for (int i=0; i<l->width; ++i, p+=2) {
        double z = 0;
        for (int t=p[0]; t<p[1]; ++t) z += x[l->indices[t]]*l->weights[t];
        if (!isfinite(z)) { dense_mlp(l,x,d,out); return; }
        if (z > 0)
            for (int t=p[1]; t<p[2]; ++t) out[l->indices[t]] += z*l->weights[t];
    }
    for (int i=0; i<d; ++i) x[i] += out[i];
}

// Certified integer path. No speculative writes to h until the loop commits.
// Each absolute-sum guard is strict, so a first inexact nonnegative result
// cannot round back into the accepted range.
#define LIMIT 0x1p53
#define DIM 64
#define ROWS 8
#define EVENTS 32

typedef struct {
    double lo[DIM], hi[DIM];
    int sorted[DIM];
} Bounds;

typedef struct {
    int count, id[ROWS];
    double x[ROWS][DIM];
    double lo[DIM], hi[DIM]; // all remaining rows
} Block;

static inline double magnitude(double a, double b) {
    return fabs(a) > fabs(b) ? fabs(a) : fabs(b);
}

static int init_bounds(Bounds *b, const double *h, int n, int d) {
    for (int j=0; j<d; ++j) {
        b->lo[j] = b->hi[j] = h[d+j];
        b->sorted[j] = 1;
    }
    for (int i=0; i<n; ++i)
        for (int j=0; j<d; ++j) {
            double x=h[i*d+j];
            if (!(fabs(x)<LIMIT) || trunc(x)!=x || (x==0 && signbit(x))) return 0;
            if (i==0) continue;
            if (x < b->lo[j]) b->lo[j]=x;
            if (x > b->hi[j]) b->hi[j]=x;
            if (i>1 && x<h[(i-1)*d+j]) b->sorted[j]=0;
        }
    return 1;
}

static int shared_head(const Layer *l, Block *b, int d) {
    double out[DIM]={0}, cost=0;
    const int *p = l->offsets + 2*l->width;
    for (int j=0; j<l->values; ++j, p+=2) {
        double sum=0, total=0;
        for (int t=p[0]; t<p[1]; ++t) {
            int c=l->indices[t];
            if (b->lo[c]!=0 || b->hi[c]!=0) return 0;
            for (int i=0; i<b->count; ++i) {
                double z=b->x[i][c]*l->weights[t];
                total += fabs(z);
                sum += z;
            }
        }
        if (!(total<LIMIT)) return 0;
        for (int t=p[1]; t<p[2]; ++t) {
            double z=sum*l->weights[t]; // o divided by n at plan construction
            cost += fabs(z);
            out[l->indices[t]] += z;
        }
    }
    if (!(cost<LIMIT)) return 0;
    for (int j=0; j<d; ++j) {
        if (out[j]==0) continue;
        if (b->lo[j]!=b->hi[j]) return 0;
        b->hi[j] = (b->lo[j] += out[j]);
        if (!(fabs(b->lo[j])<LIMIT)) return 0;
        for (int i=0; i<b->count; ++i)
            if (!(fabs(b->x[i][j] += out[j])<LIMIT)) return 0;
    }
    return 1;
}

// Exact incremental sums over a monotone run of preactivations a + x*w_i.
// Start each output with the active prefix, then add all remaining neurons.
static int single_mlp(const Layer *l, double *x, int d) {
    double out[DIM]={0}, cost=0;
    if (l->group) {
        double a=0, bound=0, u=x[l->axis];
        if (u<0) return 0;
        for (int t=0; t<l->offsets[1]; ++t) {
            int c=l->indices[t];
            if (c==l->axis) continue;
            double z=x[c]*l->weights[t];
            bound += fabs(z);
            a += z;
        }
        bound += u*magnitude(l->levels[0],l->levels[l->group-1]);
        if (!(bound<LIMIT)) return 0;
        int left=0, right=l->group;
        while (left<right) {
            int m=(left+right)/2;
            if (a+u*l->levels[m]>0) left=m+1;
            else right=m;
        }
        if (left) {
            cost = bound*l->mass;
            const double *s=l->prefix+(left-1)*2*d;
            for (int j=0; j<d; ++j) out[j]=a*s[j]+u*s[d+j];
        }
    }
    const int *p=l->offsets+2*l->group;
    for (int j=l->group; j<l->width; ++j, p+=2) {
        double z=0, bound=0;
        for (int t=p[0]; t<p[1]; ++t) {
            double a=x[l->indices[t]]*l->weights[t];
            bound += fabs(a);
            z += a;
        }
        if (!(bound<LIMIT)) return 0;
        if (z>0)
            for (int t=p[1]; t<p[2]; ++t) {
                double a=z*l->weights[t];
                cost += fabs(a);
                out[l->indices[t]] += a;
            }
    }
    if (!(cost<LIMIT)) return 0;
    for (int j=0; j<d; ++j)
        if (!(fabs(x[j]+=out[j])<LIMIT)) return 0;
    return 1;
}

typedef struct {
    double threshold, weight;
    int col;
} Event;

// For a sorted varying input, visit only intervals whose incremental
// slope or intercept is nonzero. Evaluate those rows individually.
static int sweep(Event *events, int count, int axis, Block *b,
                 const double *h, int n, int d) {
    double slope[DIM]={0}, intercept[DIM]={0};
    int changes=0;
    for (int i=0; i<count; ++i) {
        Event e=events[i];
        int c=e.col;
        changes -= (slope[c]!=0 || intercept[c]!=0);
        slope[c] += e.weight;
        intercept[c] -= e.weight*e.threshold;
        changes += (slope[c]!=0 || intercept[c]!=0);
        double upper = i+1<count ? events[i+1].threshold : INFINITY;
        if (!changes || upper<=e.threshold || upper<b->lo[axis] ||
            e.threshold>=b->hi[axis]) continue;
        int left=1, right=n;
        while (left<right) {
            int m=left+(right-left)/2;
            if (h[m*d+axis]<=e.threshold) left=m+1;
            else right=m;
        }
        for (int r=left; r<n && h[r*d+axis]<=upper; ++r) {
            int k=1;
            while (k<b->count && b->id[k]!=r) ++k;
            if (k<b->count) continue;
            if (k==ROWS) return 0;
            b->id[k]=r;
            for (int j=0; j<d; ++j)
                b->x[k][j] = b->lo[j]==b->hi[j] ? b->lo[j] : h[r*d+j];
            ++b->count;
        }
    }
    return 1;
}

static int bulk_mlp(const Layer *l, Block *b, const Bounds *bounds,
                    const double *h, int n, int d) {
    if (l->group || l->width>4*d) {
        int i=0;
        for (; i<l->used; ++i) {
            int c=l->inputs[i];
            if (b->lo[c]!=0 || b->hi[c]!=0) break;
        }
        if (i==l->used) return 1;
        if (l->group) return 0;
    }
    double out[DIM]={0}, cost=0;
    Event events[EVENTS];
    int count=0, axis=-1;
    const int *p=l->offsets;
    for (int j=0; j<l->width; ++j,p+=2) {
        double z=0, bound=0, upper=0;
        int var=-1;
        for (int t=p[0]; t<p[1]; ++t) {
            int c=l->indices[t];
            double w=l->weights[t], a=b->lo[c]*w;
            if (b->lo[c]==b->hi[c]) {
                bound += fabs(a);
                z += a;
            } else {
                double v=b->hi[c]*w;
                bound += magnitude(a,v);
                upper += w>0 ? v : a;
                var = var==-1 && w==1 ? c : -2;
            }
        }
        if (!(bound<LIMIT)) return 0;
        if (z+upper<=0) continue;
        if (var==-2) return 0;
        if (var>=0) {
            if ((axis!=-1 && axis!=var) || !bounds->sorted[var]) return 0;
            axis=var;
        }
        for (int t=p[1]; t<p[2]; ++t) {
            double w=l->weights[t];
            int c=l->indices[t];
            if (var<0) {
                cost += fabs(z*w);
                out[c] += z*w;
            } else {
                if (count==EVENTS) return 0;
                cost += (bound+1)*fabs(w);
                int k=count++;
                while (k>0 && events[k-1].threshold > -z) {
                    events[k]=events[k-1];
                    --k;
                }
                events[k]=(Event){-z,w,c};
            }
        }
    }
    if (!(cost<LIMIT)) return 0;
    if (count && !sweep(events,count,axis,b,h,n,d)) return 0;
    for (int j=0; j<d; ++j) {
        if (out[j]==0) continue;
        if (b->lo[j]!=b->hi[j]) return 0;
        b->hi[j]=(b->lo[j]+=out[j]);
        if (!(fabs(b->lo[j])<LIMIT)) return 0;
    }
    return 1;
}

static int try_loop(const Layer *layers, int length, double *h, int n, int d,
                    Bounds *bounds) {
    Block b;
    b.count=1;
    b.id[0]=0;
    memcpy(b.x[0],h,d*sizeof(double));
    memcpy(b.lo,bounds->lo,d*sizeof(double));
    memcpy(b.hi,bounds->hi,d*sizeof(double));
    for (int i=0; i<length; ++i) {
        const Layer *l=layers+i;
        if (l->q && !shared_head(l,&b,d)) return -1;
        if (!bulk_mlp(l,&b,bounds,h,n,d)) return -1;
        for (int r=0; r<b.count; ++r)
            if (!single_mlp(l,b.x[r],d)) return -1;
    }
    if (memcmp(b.lo,bounds->lo,d*sizeof(double)) ||
        memcmp(b.hi,bounds->hi,d*sizeof(double))) return -1;
    int changed=0;
    for (int r=0; r<b.count; ++r) {
        double *dst=h+b.id[r]*d;
        if (!memcmp(dst,b.x[r],d*sizeof(double))) continue;
        changed=1;
        if (r) for (int j=0; j<d; ++j) {
            double v=b.x[r][j];
            if (dst[j]!=v) bounds->sorted[j]=0;
            if (v<bounds->lo[j]) bounds->lo[j]=v;
            if (v>bounds->hi[j]) bounds->hi[j]=v;
        }
        memcpy(dst,b.x[r],d*sizeof(double));
    }
    return changed;
}

int64_t forward(const Layer *layers, int length, int n, int d, double *h,
                int64_t limit, int fast, double *trace, int64_t *stats) {
    size_t bytes=(size_t)n*d*sizeof(double);
    Bounds bounds;
    fast = fast && n>1 && d<=DIM && init_bounds(&bounds,h,n,d);
    double *prev=NULL, *out=NULL;
    int *finite=NULL;
    if (trace) memcpy(trace,h,bytes);
    int64_t done=0;
    while (done<limit) {
        int changed = fast ? try_loop(layers,length,h,n,d,&bounds) : -1;
        if (changed>=0) ++stats[1];
        else {
            fast=0;
            if (!prev) {
                prev=malloc(bytes);
                out=malloc(d*sizeof(double));
                finite=calloc((size_t)length+1,sizeof(int));
                if (!prev || !out || !finite) { done=-1; break; }
                for (int i=0; i<length; ++i) {
                    const Layer *l=layers+i;
                    finite[i]=1;
                    for (int t=0; t<l->offsets[2*l->width]; ++t)
                        if (!isfinite(l->weights[t])) finite[i]=0;
                }
            }
            memcpy(prev,h,bytes);
            for (int i=0; i<length; ++i) {
                const Layer *l=layers+i;
                if (l->q && !attention(l,h,n,d,out)) { done=-1; goto cleanup; }
                for (int r=0; r<n; ++r) sparse_mlp(l,h+r*d,d,out,finite[i]);
            }
            changed=memcmp(h,prev,bytes)!=0;
        }
        ++done;
        if (trace) { trace+=(size_t)n*d; memcpy(trace,h,bytes); }
        if (!changed) { stats[0]=1; break; }
    }
cleanup:
    free(prev);
    free(out);
    free(finite);
    return done;
}
