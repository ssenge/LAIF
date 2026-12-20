import U05Q1_Main
import U05M2_Main

/-!
# Factorization shapes of monic polynomials over finite fields

The shape of a polynomial is the multiset of degrees of its monic irreducible
factors. The lcm statistic of a shape is the lcm of its parts.
-/

open Polynomial

open scoped Classical in
noncomputable def shapeMultiset {F : Type*} [Field F] (f : F[X]) : Multiset ℕ :=
  (UniqueFactorizationMonoid.normalizedFactors f).map Polynomial.natDegree

def lcmParts (l : Multiset ℕ) : ℕ := l.toFinset.lcm id

noncomputable def Phi (n : ℕ) (t : ℝ) : Finset (Nat.Partition n) :=
  Finset.univ.filter fun l => t * Real.log n * Real.sqrt (Real.log n) / Real.sqrt 3 < Real.log (lcmParts l.parts) - Real.log n ^ 2 / 2

/-- The portion of monic polynomials of degree `n` over `F` of shape `l`. -/
noncomputable def w (n : ℕ) (F : Type) [Field F] [Fintype F] (l : Nat.Partition n) : ℝ :=
  (Nat.card {f : F[X] // f.Monic ∧ f.natDegree = n ∧ shapeMultiset f = l.parts} : ℝ) / (Fintype.card F : ℝ) ^ n

/-- [1, Theorem 4]: "For each λ ⊢ n, let w(λ, q) denote the portion of monic
polynomials of degree n over F_q that are of shape λ. Then there exists a constant
c > 0 such that for each t ≥ 1 there exists an integer n0(t) such that
Σ_{λ ∈ Φ_n(t)} w(λ, q) ≤ c e^(-t/4) for all q and all n ≥ n0(t)", where
Φ_n(t) is the set of partitions λ of n with log m(λ) − log² n / 2 > t log^(3/2) n / √3
and m(λ) is the lcm of the parts of λ. -/
def DixonPanarioThm1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t → ∃ n0 : ℕ, ∀ n ≥ n0, ∀ (F : Type) [Field F] [Fintype F],
    ∑ l ∈ Phi n t, w n F l ≤ c * Real.exp (-t / 4)

namespace U05W1

/-- Monic polynomial with coefficient vector `c`. -/
noncomputable def polyOf {F : Type*} [Field F] (n : ℕ) (c : Fin n → F) : F[X] :=
  X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ)

theorem polyOf_monic {F : Type*} [Field F] (n : ℕ) (c : Fin n → F) : (polyOf n c).Monic :=
  monic_X_pow_add (degree_sum_fin_lt c)

theorem polyOf_natDegree {F : Type*} [Field F] (n : ℕ) (c : Fin n → F) :
    (polyOf n c).natDegree = n := by
  unfold polyOf
  rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt c)]
  simp

theorem polyOf_coeff {F : Type*} [Field F] (n : ℕ) (c : Fin n → F) (j : Fin n) :
    (polyOf n c).coeff j = c j := by
  unfold polyOf
  rw [coeff_add, coeff_X_pow]
  have hs : (∑ i : Fin n, C (c i) * X ^ (i : ℕ)).coeff (j : ℕ) = c j := by
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      have : (j : ℕ) ≠ b := fun h => hb (Fin.ext h.symm)
      simp [this]
    · simp
  rw [hs, if_neg (by omega), zero_add]

theorem polyOf_injective {F : Type*} [Field F] (n : ℕ) : Function.Injective (polyOf (F := F) n) := by
  intro c d h
  funext j
  rw [← polyOf_coeff n c j, ← polyOf_coeff n d j, h]

theorem polyOf_surj {F : Type*} [Field F] (n : ℕ) (f : F[X]) (hm : f.Monic) (hd : f.natDegree = n) :
    ∃ c : Fin n → F, polyOf n c = f := by
  refine ⟨fun i => f.coeff i, ?_⟩
  have := hm.as_sum
  rw [hd] at this
  unfold polyOf
  conv_rhs => rw [this]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i) * X ^ i) n

/-- Coefficient vectors correspond to monic polynomials of degree `n`. -/
noncomputable def polyEquiv (F : Type*) [Field F] (n : ℕ) :
    (Fin n → F) ≃ {f : F[X] // f.Monic ∧ f.natDegree = n} :=
  Equiv.ofBijective (fun c => ⟨polyOf n c, polyOf_monic n c, polyOf_natDegree n c⟩)
    ⟨fun c d h => polyOf_injective n (congrArg Subtype.val h),
     fun ⟨f, hm, hd⟩ => by
      obtain ⟨c, hc⟩ := polyOf_surj n f hm hd
      exact ⟨c, Subtype.ext hc⟩⟩

theorem card_poly {F : Type*} [Field F] (n : ℕ) (P : F[X] → Prop) :
    Nat.card {c : Fin n → F // P (polyOf n c)} =
      Nat.card {f : F[X] // f.Monic ∧ f.natDegree = n ∧ P f} := by
  refine Nat.card_congr ?_
  refine (Equiv.subtypeEquiv (polyEquiv F n) (q := fun g => P g.1) (fun c => Iff.rfl)).trans ?_
  exact
    { toFun := fun g => ⟨g.1.1, g.1.2.1, g.1.2.2, g.2⟩
      invFun := fun f => ⟨⟨f.1, f.2.1, f.2.2.1⟩, f.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end U05W1
