import Mathlib
import CycC

/-!
# Common objects for the unit targets of the cyclotomic row

The cyclotomic field `K = Q(zeta_c)`, its ring of integers `R = Z[zeta_c]`, the norm
`‖x‖² = (1/n) Σ_σ |σ x|²` on `K`, the Gram matrix of the power basis, the quotient `R_q`, and
the counting probability on a finite type. Numbers `ν_c`, `ω(c)` and `τ²` are those of `CycC`.
-/

open scoped NumberField

namespace Targets

/-- The cyclotomic field `Q(zeta_c)`. -/
abbrev Kc (c : ℕ) : Type := CyclotomicField c ℚ

instance (c : ℕ) [NeZero c] : IsCyclotomicExtension {c} ℚ (Kc c) :=
  CyclotomicField.isCyclotomicExtension c ℚ

/-- Its ring of integers `R = Z[zeta_c]`. -/
abbrev Rc (c : ℕ) [NeZero c] : Type := 𝓞 (Kc c)

/-- The standard primitive `c`-th root of unity in `Kc c`. -/
noncomputable def zc (c : ℕ) [NeZero c] : Kc c := IsCyclotomicExtension.zeta c ℚ (Kc c)

/-- The Hermitian form `⟨x, y⟩ = (1/n) Σ_σ σ(x) conj(σ(y))` on `K = Q(zeta_c)`, `n = φ(c)`;
its value is real. -/
noncomputable def hip (c : ℕ) [NeZero c] (x y : Kc c) : ℝ :=
  (1 / (c.totient : ℝ)) * (∑ σ : Kc c →+* ℂ, σ x * (starRingEnd ℂ) (σ y)).re

/-- `‖x‖² = (1/n) Σ_σ |σ x|²`. -/
noncomputable def nsq (c : ℕ) [NeZero c] (x : Kc c) : ℝ := hip c x x

/-- The integral power basis `1, zeta, ..., zeta^(n-1)` of `R`. -/
noncomputable def pbasis (c : ℕ) [NeZero c] : Module.Basis (Fin c.totient) ℤ (Rc c) :=
  (IsPrimitiveRoot.integralPowerBasis
    (IsCyclotomicExtension.zeta_spec c ℚ (Kc c))).basis.reindex
    (finCongr (IsPrimitiveRoot.integralPowerBasis_dim
      (IsCyclotomicExtension.zeta_spec c ℚ (Kc c))))

/-- Coefficient `j` of `x ∈ R` in the power basis. -/
noncomputable def coef (c : ℕ) [NeZero c] (x : Rc c) (j : Fin c.totient) : ℤ := (pbasis c).repr x j

/-- Gram matrix `((1/n) Tr(zeta^(i-j)))` of the power basis for `hip`. -/
noncomputable def powGram (c : ℕ) [NeZero c] : Matrix (Fin c.totient) (Fin c.totient) ℝ :=
  fun i j => hip c (zc c ^ (i : ℕ)) (zc c ^ (j : ℕ))

/-- `μ_c²`: the largest diagonal entry of the inverse of the Gram matrix of the power basis. -/
noncomputable def muSq (c : ℕ) [NeZero c] : ℝ :=
  sSup (Set.range fun j : Fin c.totient => (powGram c)⁻¹ j j)

/-- The ring `R_q = R / qR`. -/
abbrev Rq (c : ℕ) [NeZero c] (q : ℕ) : Type := Rc c ⧸ Ideal.span {(q : Rc c)}

/-- Fraction of the elements of a finite type `α` satisfying `P` (the probability for the uniform
distribution on `α`). -/
noncomputable def prob (α : Type*) (P : α → Prop) : ℝ :=
  (Nat.card {a // P a} : ℝ) / (Nat.card α : ℝ)

/-- `ν'_c = 1` if `c = 2^a m'` with `a ≥ 2` and `m'` odd, and `ν'_c = ν_c` otherwise. -/
noncomputable def nuPrime (c : ℕ) [NeZero c] : ℝ :=
  if 4 ∣ c then 1 else CycC.nu c

/-- `w(q)`: the number of primes dividing both `q` and `c̃ = lcm(2, c)`. -/
def wq (c q : ℕ) : ℕ := (q.primeFactors ∩ (Nat.lcm 2 c).primeFactors).card

/-- `|Tr(ζ^t)|/n` in closed form: `1/φ(u)` if `u = c / gcd(t, c)` is squarefree and `0` otherwise
(the absolute value of the exponential sum divided by `n`). -/
noncomputable def ramAbs (c : ℕ) (t : ℤ) : ℝ :=
  if Squarefree (c / Int.gcd t c) then 1 / ((c / Int.gcd t c).totient : ℝ) else 0

/-- Splitting of rational primes in `Q(ζ_c)` ([5, Theorem 2.13]): write `c̃ = lcm(2, c) = p^v c'`
with `p ∤ c'`, and let `f` be the order of `p` modulo `c'`. Then there are `φ(c')/f` primes of `R`
above `p`; each has norm `p^f` and ramification index `φ(p^v)`. -/
def CycSplitting (c : ℕ) [NeZero c] : Prop :=
  ∀ p : ℕ, p.Prime →
    (Nat.card {P : Ideal (Rc c) // P.IsPrime ∧ P ≠ ⊥ ∧ (p : Rc c) ∈ P} =
        (Nat.lcm 2 c / p ^ (Nat.lcm 2 c).factorization p).totient /
          orderOf (p : ZMod (Nat.lcm 2 c / p ^ (Nat.lcm 2 c).factorization p))) ∧
    ∀ P : Ideal (Rc c), P.IsPrime → P ≠ ⊥ → (p : Rc c) ∈ P →
      Ideal.absNorm P =
          p ^ orderOf (p : ZMod (Nat.lcm 2 c / p ^ (Nat.lcm 2 c).factorization p)) ∧
        Ideal.ramificationIdx P ℤ =
          (p ^ (Nat.lcm 2 c).factorization p).totient

/-- The ideal `qR`. -/
noncomputable abbrev qI (c : ℕ) [NeZero c] (q : ℕ) : Ideal (Rc c) := Ideal.span {(q : Rc c)}

/-- All coefficients of `x ∈ R` in the power basis have absolute value at most `B`. -/
def CoefBound (c : ℕ) [NeZero c] (B : ℕ) (x : Rc c) : Prop := ∀ j, |coef c x j| ≤ (B : ℤ)

/-- The coefficient vector of the class of `x` modulo `q`: `coefq` of the class of `x` is the vector of
coefficients of `x` reduced modulo `q`. -/
noncomputable def coefq (c : ℕ) [NeZero c] (q : ℕ) (y : Rq c q) : Fin c.totient → ZMod q :=
  fun j => (coef c (Function.surjInv (Ideal.Quotient.mk_surjective (I := qI c q)) y) j : ZMod q)

/-- Concrete instances of the closed-form definitions. -/
theorem wq_instance : wq 12 6 = 2 := by
  unfold wq; decide +kernel

theorem ramAbs_instance : ramAbs 3 1 = 1 / 2 := by
  have h : Int.gcd (1 : ℤ) ((3 : ℕ) : ℤ) = 1 := by decide
  have h3 : Nat.totient 3 = 2 := by decide
  have hs : Squarefree 3 := Nat.squarefree_iff_prime_squarefree.mpr (fun x hx => by
    intro hd; have := Nat.le_of_dvd (by norm_num) ((Dvd.intro _ rfl).trans hd); have := hx.two_le; interval_cases x <;> omega)
  simp [ramAbs, h3, hs]

theorem nuPrime_instance : nuPrime 4 = 1 := by simp [nuPrime]

theorem prob_instance : prob Bool (fun _ => True) = 1 := by
  simp [prob]

end Targets
