import Mathlib
import MlweI
/-!
# The torus of the number field and its product noise

For the cyclotomic ring of conductor `c`, the torus `(q^{-1} R / R)` at the digit precision `p` is
the finite group `(Z / (q 2^p))^N`, indexed by the slot group `U` of the `N = φ(c)` coordinates.  The map
`ι : x ↦ x / q` sends a residue vector `x ∈ F^U`, `F = Z / q`, to `2^p x`.  The noise is the
product of one-dimensional discrete Gaussian weights of rate `α` on the centred representatives.
We prove that `ι` is injective and equivariant for the slot permutations, and that the product
noise is a positive probability law that is invariant under the slot permutations.  The result is
an `Alg8` for every conductor, every modulus and every precision.
-/
open Real Finset

namespace U11L2
open MlweI

/-- The modulus of one coordinate of the torus: `q 2^p` (with `q` replaced by `2` if not prime). -/
def modT (q p : ℕ) : ℕ := pr q * 2 ^ p

instance (q p : ℕ) : NeZero (modT q p) :=
  ⟨Nat.mul_ne_zero (pr_fact q).out.ne_zero (pow_ne_zero _ two_ne_zero)⟩

/-- The torus at precision `p`: the group `(Z / (q 2^p))^U`. -/
abbrev Tor (c q p : ℕ) := Ufam c → ZMod (modT q p)

/-- The scalar embedding `Z / q → Z / (q 2^p)`, `x ↦ 2^p x`, that is `x ↦ x / q` on the grid
`(1 / (q 2^p)) Z / Z`. -/
def ι0 (q p : ℕ) : ZMod (pr q) →+ ZMod (modT q p) :=
  ZMod.lift (pr q) ⟨(AddMonoidHom.mulLeft ((2 : ZMod (modT q p)) ^ p)).comp
    (Int.castAddHom (ZMod (modT q p))), by
      simp only [AddMonoidHom.comp_apply, Int.coe_castAddHom, AddMonoidHom.coe_mulLeft]
      have h : (((pr q * 2 ^ p : ℕ)) : ZMod (modT q p)) = 0 := ZMod.natCast_self _
      push_cast at h ⊢
      rw [mul_comm]; exact h⟩

lemma ι0_natCast (q p n : ℕ) : ι0 q p (n : ZMod (pr q)) = ((2 ^ p * n : ℕ) : ZMod (modT q p)) := by
  have h : (n : ZMod (pr q)) = ((n : ℤ) : ZMod (pr q)) := (Int.cast_natCast n).symm
  unfold ι0
  rw [h, ZMod.lift_coe (pr q)]
  simp

/-- `ι0` is injective. -/
lemma ι0_injective (q p : ℕ) : Function.Injective (ι0 q p) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hxv : x = ((x.val : ℕ) : ZMod (pr q)) := (ZMod.natCast_zmod_val x).symm
  rw [hxv, ι0_natCast, ZMod.natCast_eq_zero_iff] at hx
  have h1 : pr q ∣ x.val := by
    unfold modT at hx
    rw [mul_comm (pr q)] at hx
    exact (Nat.mul_dvd_mul_iff_left (pow_pos two_pos p)).1 hx
  rw [hxv]
  exact (ZMod.natCast_eq_zero_iff _ _).2 h1

/-- The map `x ↦ x / q` from the residue vectors to the torus. -/
def ιT (c q p : ℕ) : (Ufam c → ZMod (pr q)) →+ Tor c q p :=
  AddMonoidHom.compLeft (ι0 q p) (Ufam c)

lemma ιT_injective (c q p : ℕ) : Function.Injective (ιT c q p) := by
  intro x y h
  funext u
  exact ι0_injective q p (congrFun h u)

/-! ### The product noise -/

/-- The one-dimensional weight of rate `α` at a residue `y` of `Z / (q 2^p)`: the Gaussian weight
`exp (-π (y' / (q 2^p) / α)^2)` of its centred representative `y'`. -/
noncomputable def gw (q p : ℕ) (α : ℝ) (y : ZMod (modT q p)) : ℝ :=
  Real.exp (-π * (((ZMod.valMinAbs y : ℤ) : ℝ) / (modT q p : ℝ) / α) ^ 2)

lemma gw_pos (q p : ℕ) (α : ℝ) (y : ZMod (modT q p)) : 0 < gw q p α y := Real.exp_pos _

lemma gw_le_one (q p : ℕ) (α : ℝ) (y : ZMod (modT q p)) : gw q p α y ≤ 1 := by
  unfold gw
  rw [Real.exp_le_one_iff]
  have := Real.pi_pos
  nlinarith [sq_nonneg ((((ZMod.valMinAbs y : ℤ) : ℝ) / (modT q p : ℝ) / α))]

/-- The normalised product law on `S^U` of a positive weight `g` on `S`. -/
noncomputable def prodLaw {S U : Type} [Fintype S] [Fintype U] (g : S → ℝ) (x : U → S) : ℝ :=
  (∏ u, g (x u)) / (∑ s, g s) ^ Fintype.card U

lemma prodLaw_sum {S U : Type} [Fintype S] [Fintype U] [DecidableEq U] (g : S → ℝ)
    (hg : ∀ s, 0 < g s) [Nonempty S] : ∑ x : U → S, prodLaw g x = 1 := by
  unfold prodLaw
  rw [← Finset.sum_div]
  have h := Finset.prod_univ_sum (fun _ : U => (Finset.univ : Finset S)) (fun _ s => g s)
  rw [Fintype.piFinset_univ, Finset.prod_const, Finset.card_univ] at h
  rw [← h]
  have : 0 < (∑ s, g s) ^ Fintype.card U :=
    pow_pos (Finset.sum_pos (fun s _ => hg s) Finset.univ_nonempty) _
  exact div_self this.ne'

lemma prodLaw_pos {S U : Type} [Fintype S] [Fintype U] (g : S → ℝ) (hg : ∀ s, 0 < g s)
    [Nonempty S] (x : U → S) : 0 < prodLaw g x := by
  unfold prodLaw
  exact div_pos (Finset.prod_pos fun u _ => hg _)
    (pow_pos (Finset.sum_pos (fun s _ => hg s) Finset.univ_nonempty) _)

lemma prodLaw_perm {S U : Type} [Fintype S] [Fintype U] (g : S → ℝ) (e : U ≃ U) (x : U → S) :
    prodLaw g (fun u => x (e u)) = prodLaw g x := by
  unfold prodLaw
  rw [Equiv.prod_comp e (fun u => g (x u))]

/-- The noise law of rate `α` on the torus. -/
noncomputable def nuT (c q p : ℕ) (α : ℝ) (x : Tor c q p) : ℝ := prodLaw (gw q p α) x

lemma nuT_sigma (c q p : ℕ) (α : ℝ) (t : Ufam c) (x : Tor c q p) :
    nuT c q p α (σEquiv (F := ZMod (modT q p)) (U := Ufam c) t x) = nuT c q p α x := by
  unfold nuT
  exact prodLaw_perm (gw q p α) (Equiv.mulLeft t⁻¹) x

/-- The algebra of conductor `c`, modulus `q` and precision `p`: the torus is the finite grid
`(Z / (q 2^p))^U`, `ι : x ↦ x / q`, the noise is the product of one-dimensional Gaussian weights. -/
noncomputable def algT (c q p : ℕ) : Alg8 c q where
  F := ZMod (pr q)
  U := Ufam c
  T := Tor c q p
  he := (alg8 c q).he
  hF := (alg8 c q).hF
  σ := fun t => σEquiv t
  ι := ιT c q p
  hσ := fun t x => rfl
  ν := nuT c q p
  hν0 := fun α x => (prodLaw_pos _ (gw_pos q p α) x).le
  hνpos := fun α x => prodLaw_pos _ (gw_pos q p α) x
  hν1 := fun α => prodLaw_sum _ (gw_pos q p α)
  hνσ := fun α t x => nuT_sigma c q p α t x

end U11L2
