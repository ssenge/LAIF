# Own implementation of the greedy multi-stage rule of the source (arXiv 2512.00733), exact rationals.
import heapq, itertools, sys
from fractions import Fraction as Q
def greedy(sizes, m, speeds):
    """sizes in the given order; stage i has m[i] machines of speed speeds[i]. Jobs enter stage 1 at time 0 in the given order;
    at each later stage they enter by completion time of the previous stage (ties: given order) and join the machine free earliest."""
    n=len(sizes); rel=[Q(0)]*n; order=list(range(n))
    for i in range(len(m)):
        order.sort(key=lambda j:(rel[j],j))
        free=[(Q(0),k) for k in range(m[i])]; heapq.heapify(free)
        comp=[None]*n
        for j in order:
            f,k=heapq.heappop(free)
            c=max(f,rel[j])+Q(sizes[j])/Q(speeds[i])
            comp[j]=c; heapq.heappush(free,(c,k))
        rel=comp
    return max(rel)
def best_order(sizes,m,speeds,orders):
    return min(greedy([sizes[j] for j in o],m,speeds) for o in orders)
if __name__=="__main__":
    # small exact instance: k=2, m=(2,2), speeds (1/2,1)
    sz=[1,3,1,1,1,2,1,6]; m=[2,2]; sp=[Q(1,2),Q(1)]
    g=greedy(sz,m,sp)
    ub=min(greedy([sz[j] for j in o],m,sp) for o in itertools.permutations(range(8)))
    # OPT >= 18: the job of size 6 needs 6/(1/2) + 6/1 = 18 even alone
    print("k=2, m=(2,2), speeds (1/2,1), sizes",sz,": greedy",g,"feasible (best job order)",ub,"ratio",g/ub)
