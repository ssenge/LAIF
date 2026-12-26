"""Builds and checks an explicit fixed edge sequence proving an upper bound on rho_3 (see PROOFS.md). Python 3 + numpy.
usage: python verify_instance.py [data.json]      default: ../data/instance_L80.json next to this script
Data: levels y_1<...<y_m (positive integers); multiplicity {price: number of vertices}; triples {level: [[a,b,c,count],...]}.
A triple (a,b,c) asks for vertices of price at least a, b, c. Price 0 means a new vertex of price 0.
Levels are run from the highest to the lowest. All checks below use only the built arrays, in integer arithmetic."""
import sys,json,os,time
from fractions import Fraction
import numpy as np
def main(path):
    t0=time.time();d=json.load(open(path));levels=d["levels"]
    assert levels==sorted(set(levels)) and levels[0]>0 and all(type(y) is int for y in levels)
    items=sorted(((int(v),c) for v,c in d["multiplicity"].items()),reverse=True)
    assert all(v>0 and c>=0 for v,c in items)
    base=np.repeat([v for v,_ in items],[c for _,c in items]).astype(np.int64)   # prices, decreasing
    nb=len(base);nv=nb;blocks=[]
    for y in reversed(levels):
        tr=np.array(d["triples"][str(y)],dtype=np.int64).reshape(-1,4)
        ask=np.repeat(tr[:,:3],tr[:,3],axis=0);flat=ask.ravel();edge=np.empty(len(flat),np.int64)
        pos=np.nonzero(flat>0)[0];pos=pos[np.argsort(-flat[pos],kind="stable")]
        assert len(pos)<=nb,"not enough vertices"
        edge[pos]=np.arange(len(pos))                     # r-th largest request gets the r-th most expensive vertex
        zero=np.nonzero(flat==0)[0];edge[zero]=np.arange(nv,nv+len(zero));nv+=len(zero)
        blocks.append(edge.reshape(-1,3))
    price=np.concatenate([base,np.zeros(nv-nb,np.int64)])
    # ---- checks ----
    total=0
    for i,(y,B) in enumerate(zip(reversed(levels),blocks)):
        assert (price[B].sum(axis=1)>=y).all(),("price sum",y)
        assert len(np.unique(B))==B.size,("not a matching",y)       # also: three different vertices per edge
        below=levels[len(levels)-2-i] if i+1<len(levels) else 0
        total+=(y-below)*len(B)
    # sequence = first occurrences; a triple seen at a higher level is already present and is not presented again
    A=np.sort(np.concatenate(blocks),axis=1);key=(A[:,0]*nv+A[:,1]);assert nv**2<2**62
    o=np.lexsort((A[:,2],key));new=np.ones(len(A),bool)
    new[o[1:]]=(key[o[1:]]!=key[o[:-1]])|(A[o[1:],2]!=A[o[:-1],2])
    seq=np.concatenate(blocks)[new];S=int(price.sum());r=Fraction(S,total)
    print("levels",len(levels),"vertices",nv,"distinct edges",len(seq),"(repeats removed:",int((~new).sum()),")")
    print("largest matching used",max(map(len,blocks)),"S =",S," weighted sum of matchings =",total)
    print("rho_3 <=",r,"=",float(r)," all checks passed, %.1f s"%(time.time()-t0))
if __name__=="__main__":
    main(sys.argv[1] if len(sys.argv)>1 else os.path.join(os.path.dirname(os.path.abspath(__file__)),"../data/instance_L80.json"))
