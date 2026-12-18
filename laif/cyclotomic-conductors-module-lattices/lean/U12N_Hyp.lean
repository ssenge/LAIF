import Mathlib
import U12N_Steps

/-!
# Theorem 21(a): the named hypotheses

The algorithmic objects of the reduction (the module version of the dilate-and-reduce procedure, a trial for
Module-SIS, the iteration that combines trials) have no machine model here. Each enters as an abstract proposition
that names the property: `Reduce` (the dilate-and-reduce procedure for module lattices has the properties of its
version for general lattices) and `Strong` (the trial of Algorithm 10.9 is a strong trial for every pair of a basis
of a module lattice and a width). The named hypotheses are implications between these propositions and the facts
proved in `U12N_Steps`.

* `ThmAa`: [7, Theorem A(a) with Proposition 6.5 and Theorem 6.6], valid for every lattice.
* `ThmACost`: the running time of [7, Theorem A(a)], valid for every lattice.
* `ModuleDilateReduce`: our own statement, extending [7, Proposition 10.7] to general conductor.
* `ModuleTrial`: our own statement, extending [7, Proposition 10.10] to general conductor and modulus.
-/

open Finset Matrix Polynomial
open CycF CycH CycJ

namespace U12N

/-- [7, Theorem A(a), with Proposition 6.5 and Theorem 6.6] (valid for every lattice and every ring, the source
states it for the lattices on which the dilate-and-reduce procedure and the trials are available): if the
dilate-and-reduce procedure has its properties (`Reduce`) and the trial is strong for every pair of a basis and a
width (`Strong`), then, when `q >= C beta D^{1/2} ln D`, the output `out` of the algorithm consists, except with
probability at most `2^{-D}`, of linearly independent vectors of the lattice that satisfy the covering property
(`L' ⊆ span{v_i : |v_i| <= C beta D^{1/2} eta_eps(L')}` with `eps = (delta/(D m))^C`) and approximate the filtration by
minima within `C beta (D ln(D m/delta))^{1/2}` (the property `Thm21aProbMin`). -/
def ThmAa {Ω F : Type*} [Fintype Ω] [NormedAddCommGroup F] [NormedSpace ℝ F] (Reduce Strong : Prop)
    (Dm : CycH.Dist Ω) (ΛF : Submodule ℤ F) (ηF : ℝ → Submodule ℤ F → ℝ) (C β δ : ℝ) (D m : ℕ) (q : ℝ)
    (out : Ω → Fin D → F) : Prop :=
  Reduce → Strong → Thm21aProbMin Dm ΛF ηF C β δ D m q out

/-- [7, Theorem A(a), running time] (valid for every lattice): under `Reduce` and `Strong` the run has at most
`ct (s+1)^et` trials, each with at most `cs (s+1)^es` Gaussian samples and `ca (s+1)^ea` further operations,
where `s` bounds the bit length of the input, `m` and `1/delta`. The constants are absolute. -/
def ThmACost (Reduce Strong : Prop) (p : Plan) (s ct et cs es ca ea : ℕ) : Prop :=
  Reduce → Strong → p.trials ≤ ct * (s + 1) ^ et ∧ p.samples ≤ cs * (s + 1) ^ es ∧
    p.arith ≤ ca * (s + 1) ^ ea

/-- Our own statement, extending [7, Proposition 10.7] (and Algorithm 10.6) to general conductor. In [7] the
dilation along `a` averages `(x^j a)(x^j a)^T` over `j < N`, which commutes with `x` because `x^N = -1`; for a
general conductor the average over `j < n` does not commute with `zeta`, and the average over the `c` powers of
`zeta` is used (Lemma 23). If the dilations have the properties of `DilationFacts` and the largest smooth sublattice
of a module lattice is a module lattice (`SmoothStable`), then the dilate-and-reduce procedure for module lattices
has the properties of [7, Proposition 10.7] (`Reduce`). -/
def ModuleDilateReduce (Reduce dil smooth : Prop) : Prop :=
  dil → smooth → Reduce

/-- Our own statement, extending [7, Proposition 10.10] to general conductor and modulus. Three steps of [7]
do not extend as stated. (1) [7, Lemma 10.8] needs a prime power modulus (Nakayama for `p = 2`, and `x^N + 1`
squarefree modulo `p` for odd `p`); for a general conductor `Phi_c` is not squarefree modulo the primes dividing
`c`, and for a general `q` there is no prime `p`; it is replaced by Lemma 22 with the test `gcd(det, q) = 1`, which
succeeds with probability at least `e^{-4w}/(2 ln^{1/2}(2q))` (Lemma 13(b)) instead of more than `1/4`
(`DrawFail`). (2) The bound `|M(c)| <= N^{1/2} |c|` for the action of a ring element (a combination of the `N`
isometries `x^j`) is replaced by Lemma 24 (`ActionFacts`). (3) The condition `q >= 2 b ln(2D+4)/pi` is
`QBoundOK`. Under these, Algorithm 10.9 is a strong trial for every pair (`Strong`). -/
def ModuleTrial (Strong draws qbound action : Prop) : Prop :=
  draws → qbound → action → Strong

end U12N
