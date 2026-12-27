import heapq
from sim import greedy
from fractions import Fraction as Q
# item 4: k=5, m=(1,40,40,40,40), a_i = 1/s_i = (20,708,370,386,401); order: 18007 x size 1, 30 x 285, 9653 x size 1, one 400
a=[20,708,370,386,401]; m=[1,40,40,40,40]; sp=[Q(1,x) for x in a]
sizes=[1]*18007+[285]*30+[1]*9653+[400]
g=greedy(sizes,m,sp)
f=greedy(sorted(sizes,reverse=True),m,sp)
print("n",len(sizes),"greedy",g,"big-to-small feasible",f,"ratio",float(g/f), g/f)
