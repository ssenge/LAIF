# Weighted committee assignment with three, four and five members

Posted 2026-12-27.

## Result

A committee of k\_j out of m candidates is chosen in round j, and round j has weight d\_j. Candidate i is owed the fraction x\_ij of round j. Conjecture 20 of [1] says that the committees can be chosen so that after every round each candidate
is within one round of the largest weight of the total owed.

| Setting | Previous best bound | Our bound | Status |
|---|---|---|---|
| Weighted committee assignment (Conjecture 20 of [1]): x in [0,1]^(m×n) with integer column sums k\_j, weights d\_j > 0; find y in {0,1}^(m×n) with the same column sums and all prefix errors at most max d | Proved when every k\_j = 1 (weighted chairman assignment [1]); stated as a conjecture for general k\_j [1] | True for m = 3, and there column j of y can be chosen without knowing later columns (Theorem A); true for m = 4 (Theorem C); true for m = 5 if every k\_j is in {0, 2, 3, 5} (Theorem D). No constant below 1 in place of 1 · max d works for any m ≥ 3 (Theorem B) | A, B: Proof.paper. C, D: Proof.paper, with finitely many cases of linear arithmetic decided by two solvers |

## Problem and conventions
Input: m,n≥1, d in R^n\_{>0}, x in [0,1]^{m x n} with integer column sums k\_j. Wanted: y in {0,1}^{m x n} with the same column sums and
|Σ\_{j≤t} d\_j(x\_ij-y\_ij)| ≤ max d for all i,t. Scale max d = 1, so d\_j in (0,1]. disc = prefix sum of d\_j(y\_ij-x\_ij); a disc vector s has sum 0. Box: all |s\_i|≤1. a\_i=d x\_i in [0,d], sum a = k d.
Columns with k=0 or k=m have y=x and change nothing. s(R)=sum of s\_i over R.
Negation: (x,y,s) -> (1-x,1-y,-s) turns k into m-k and keeps the box.

## Theorem A: three candidates
**Theorem A.** For m=3 the bound holds, and column j of y can be chosen from the columns up to j only.

Proof. Let s be the disc before a column, s in the box. By negation take k=1. Let p\_i=s\_i-a\_i. Then sum p=-d and p\_i≤1.
Selecting row i gives p+d e\_i. It is in the box iff p\_i+d≤1 and p\_j≥-1 for j ≠ i, since p\_i+d ≥ -1-d x\_i+d ≥ -1 always.

(a) At most one p\_i is < -1: if two were, the third would be > 2-d ≥ 1.

(b) If p\_i<-1, select i: p\_i+d<0, and the other two are ≥ -1.

(c) If all p\_i≥-1, select a smallest: p\_i≤-d/3, so p\_i+d≤2d/3<1. ∎

## Theorem B: no constant below 1
The closest known result is Proposition 4 of [1]: 1-δ for m=3 and k\_j=1 under the extra condition y=0 where x=0. Theorem B has no such condition and uses mixed column sums.
**Theorem B.** For m≥3, N≥2, δ=1/N there is x with 2(N-1) unit-weight columns such that every y has some |disc|≥1-δ.
Rows i>3 have x=0. Repeat N-1 times on rows 1,2,3: A=(1-δ,δ,1), k=2; B=(0,1-δ,δ), k=1.

Proof. Suppose all |disc|<1-δ. A row i>3 is never selected (its first selection gives disc 1). Claim: after r rounds disc=(r δ,0,-r δ).
A leaves out one of rows 1,2,3. Leaving out 3 gives disc\_3=-r δ-1; leaving out 1 gives disc\_2=1-δ; both are excluded. So 2 is left out: ((r+1)δ,-δ,-r δ).
B selects one row. Selecting 1 gives disc\_1>1; selecting 3 gives disc\_2=-1. So 2 is selected: ((r+1)δ,0,-(r+1)δ). After N-1 rounds disc\_1=1-δ, contradiction. ∎
With A and C the best constant for m=3 and m=4 is therefore 1. When all k\_j=1 it is 1-1/(2m-2) [1, Theorem 1].

## Theorem C: four candidates
**Theorem C.** Conjecture 20 of [1] holds for m=4.
W = {s : sum 0, |s(R)|≤1 for every R}; for m=4 this says |s\_i|≤1 and s\_i+s\_j≥-1 for all pairs (complements give the upper bounds).
Type II pair {u,v}: both in the box, v=u+δ(e\_i-e\_j), 0<δ≤1, and for some row l not in {i,j}: u\_i+u\_l<-1 and v\_j+v\_l<-1.
**Lemma.** Let S be {s} with s in W, or a Type II pair. For every d in (0,1], k in {1,2,3} and a in [0,d]^4 with sum kd, among the successors s-a+d 1\_T (s in S, |T|=k)
there is a member of W, or there are two that form a Type II pair.

Proof of the theorem from the lemma: start with {0}, 0 in W. By induction there is after each column a set S as in the lemma whose members are all reached by selections
with every prefix in the box (successors are taken only from members of S, and all members of S are in the box). Any member after column n gives y. ∎

Proof of the lemma: by symmetry of the rows i=1,j=2,l=3 in a Type II start. For each start type and k the negation is a quantifier-free linear real formula (`sim/four.py`).
z3 and cvc5 both answer "unsatisfiable" for all six; the hypotheses alone are satisfiable.

Proof by hand of one part (start W, k=1). Let p=s-a, sum p=-d, p(R)≥-1-a(R). Selecting i lands in W iff every R with p(R)<-1 ("bad") contains i: a set containing i gains d and p(R)+d≥-1.
(i) Bad sets A,B are not disjoint, since -2 > p(A)+p(B)=p(A ∪ B)≥-1-d is impossible. (ii) If A ∪ B is everything, then p(A ∩ B)=p(A)+p(B)+d<-2+d≤-1, so A ∩ B is bad.
Hence inclusion-minimal bad sets meet pairwise and no two cover all rows. If they have no common row, no one is a singleton; two triples cover everything; a triple and a pair not inside it cover everything.
So all are pairs, and pairwise meeting pairs without a common row are {1,2},{1,3},{2,3} after renaming. Take u=p+d e\_2 and v=p+d e\_1: u\_1+u\_3=p\_1+p\_3<-1 and v\_2+v\_3<-1, δ=d, l=3.
Box for v (u is alike): v\_2,v\_3,v\_4≥-1 since no singleton is bad; {2,3,4} is not bad (with {1,2} it would make {2} bad), so v\_1=-p(234)≤1; v\_1≥-1+d; v\_j=p\_j≤1. ∎
The Type II starts and k=2 rest on the solvers only.

## Theorem D: five candidates
**Theorem D.** Conjecture 20 of [1] holds for m=5 if every column sum is in {0,2,3,5}.
Exact star: S={b+s e e\_i : i in C}, C nonempty, s=+1 or -1, 0<e≤1, all members in the box. A single vector is the case |C|=1.
Exact product: S = the set of ALL box vectors of the form b+s1 e e\_i+s2 f e\_j with i in C1, j in C2; 0<e,f≤1.
(P): for every nonempty proper R some member of S has s(R)≥-1.
**Lemma (reached vectors).** A vector is reached if some choice of the columns so far leads to it with every prefix in the box. Let every member of S be reached (its whole history lies in the box). Fix a column. Then every member of the following sets S' is reached:

 (a) S an exact star or a one-item star contained in S (one of the two items fixed; or the vectors (i,j),(j,i) for signs (+,+); or the vectors (i,i) for signs (+,-)), one selection T for all its members,
     S' = the successors in the box. S' is an exact star.

 (b) such a star, and T=U+x (|U|=k-1, x not in U) or T=V-x (|V|=k+1, x in V) with x undecided; S' = all successors in the box. S' is an exact product: every star member was present,
     so a vector of the new product is a successor of a member of S, and S' contains all those in the box.
     (Vectors (i,j),(j,i) differ by (e-f)(e\_i-e\_j), so they form a star of weight |e-f|≤1; if e=f they are one vector. Same for (i,i),(j,j) with signs (+,-).)

 (c) S an exact product, one selection T for all, A in C1, B in C2 such that EVERY box vector of the new product over A x B has its predecessor in S; S' = the box vectors of the new product over A x B.

Proof. In (a),(b) S' is by definition a set of box successors of reached vectors. In (c) this is the stated condition. ∎
**Lemma (one step, m=5).** (i) S an exact star with (P), any k in {1,2,3,4}; or (ii) S an exact product with (P) that contains no star with (P), k in {2,3}. Then some S' from (a)-(c) has (P).
If an exact product contains a star with (P), continue with that star. {0} is an exact star with (P). Columns with k in {0,5} change nothing. So the two lemmas give the theorem by induction.
Cases computed: star with s=+1, k=1..4 (s=-1 by negation); signs (+,+), k=2,3; signs (+,-), k=2 (k=3 by negation); (-,-) by negation.
z3 and cvc5 both find no counterexample in any of the seven cases (`sim/five.py`).

## Checks

- `sim/check.py` runs the rule of Theorem A on random inputs with exact fractions, and verifies Theorem B exhaustively for m = 3, 4, 5 and N = 2 to 10.
- `sim/four.py` states the one-step lemma of Theorem C as linear real arithmetic and asks the solver z3 for a counterexample; there is none. It writes each case to a file, so that a second solver can read it. The solver cvc5 gives the same answers.
- `sim/five.py` does the same for the step lemma of Theorem D, with one case per call. The solver cvc5 gives the same answers here too.

## Scope and limits

- Open: m = 5 with a column sum of 1 or 4 beside others, and m ≥ 6. For column sums all equal to 1 the result of [1] covers every m.
- Theorems C and D rest on the correctness of the solvers and of the stated formulas; they have no proof by hand except for the part shown.
- For m = 3 and all column sums 1, a greedy rule with the bound 5/6 is recalled in [1]; Theorem A adds mixed column sums.

## Files

- `sim/check.py` (standard library only), `sim/four.py`, `sim/five.py` (need the Python package `z3-solver`).

## References

[1] S. Liu, V. Reis, "Weighted Chairman Assignment and Flow-Time Scheduling", ITCS 2026, LIPIcs, article 98; arXiv:2511.18546.
