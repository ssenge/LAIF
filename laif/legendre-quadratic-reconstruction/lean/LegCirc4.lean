import Mathlib
import LegCirc
import LegA
import LegB
import LegE
import LegModel
import LegOdd
import LegCirc3

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

/-!
# Theorem 3 for odd `n`: the hyperplane circuit

For `n = m + 1` and a hyperplane `H = {x : ν · x = b} = x₀ + P F^m` the register `F^m` is embedded in `F^n`
by the gate `|y⟩ ↦ |x₀ + P y⟩`. This gate is an isometry when `P` is injective (rank `n - 1`). The query
gate of the even circuit on `F^m`, with the restricted function `y ↦ f(x₀ + P y)`, is the query gate on `F^n`
conjugated by the embedding. The restricted function is the quadric `(y + s_H)ᵀ A_H (y + s_H) - D_H`
with `A_H = Pᵀ A P`, so the even circuit `LegCirc3.state4` of dimension `m` applies, and its
measurement distribution is the odd-`n` model `LegOdd.hpP`.
-/

open Finset Matrix

noncomputable section

namespace LegCirc4

open LegCirc (nrm isq)

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ### The embedding gate -/

section Embed

variable {m n : ℕ}

/-- The embedding `F^m → F^n`, `y ↦ x₀ + P y`. -/
def embed (x0 : Fin n → F) (P : Matrix (Fin n) (Fin m) F) (y : Fin m → F) : Fin n → F := x0 + P *ᵥ y

theorem embed_injective (x0 : Fin n → F) {P : Matrix (Fin n) (Fin m) F} (hP : Function.Injective P.mulVec) :
    Function.Injective (embed x0 P) := fun y y' h => hP (add_left_cancel h)

/-- The image of the embedding is the hyperplane `ν · x = b` (`P` a basis of `ν^⊥`, `ν · x₀ = b`). -/
theorem mem_range_embed {ν : Fin n → F} {P : Matrix (Fin n) (Fin m) F} (hP : LegE.IsPerpBasis ν P)
    {x0 : Fin n → F} {b : F} (hx0 : ν ⬝ᵥ x0 = b) (x : Fin n → F) :
    (∃ y, embed x0 P y = x) ↔ ν ⬝ᵥ x = b := by
  constructor
  · rintro ⟨y, rfl⟩
    have : ν ⬝ᵥ (P *ᵥ y) = 0 := (hP.2 _).2 ⟨y, rfl⟩
    simp [embed, dotProduct_add, this, hx0]
  · intro hx
    have : ν ⬝ᵥ (x - x0) = 0 := by rw [dotProduct_sub, hx, hx0, sub_self]
    obtain ⟨y, hy⟩ := (hP.2 _).1 this
    exact ⟨y, by simp [embed, ← hy]⟩

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

/-- Push a state forward along a map: `(push e v)(x) = Σ_{e y = x} v(y)`. For an injective `e` this is the
gate `|y⟩ ↦ |e y⟩`. -/
def push (e : α → β) (v : α → ℂ) : β → ℂ := fun x => ∑ y, if e y = x then v y else 0

theorem push_apply (e : α → β) (he : Function.Injective e) (v : α → ℂ) (y : α) :
    push e v (e y) = v y := by
  unfold push
  rw [Finset.sum_eq_single y]
  · simp
  · intro y' _ hy'; rw [if_neg]; exact fun h => hy' (he h)
  · simp

theorem push_apply_of_not (e : α → β) (v : α → ℂ) (x : β) (hx : ¬ ∃ y, e y = x) :
    push e v x = 0 := by
  unfold push
  exact Finset.sum_eq_zero fun y _ => by rw [if_neg]; exact fun h => hx ⟨y, h⟩

/-- **The embedding gate is an isometry** when the embedding is injective. -/
theorem push_nrm (e : α → β) (he : Function.Injective e) (v : α → ℂ) : nrm (push e v) = nrm v := by
  unfold nrm
  have h1 : ∀ x, Complex.normSq (push e v x) = ∑ y, if e y = x then Complex.normSq (v y) else 0 := by
    intro x
    by_cases hx : ∃ y0, e y0 = x
    · obtain ⟨y0, rfl⟩ := hx
      rw [push_apply e he, Finset.sum_eq_single y0]
      · simp
      · intro y' _ hy'; rw [if_neg]; exact fun h => hy' (he h)
      · simp
    · rw [push_apply_of_not e v x hx, map_zero]
      exact (Finset.sum_eq_zero fun y _ => by rw [if_neg]; exact fun h => hx ⟨y, h⟩).symm
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp

/-- The pushforward with a spectator register (the oracle flag). -/
def pushS {S : Type*} (e : α → β) (v : α × S → ℂ) : β × S → ℂ := fun p => push e (fun y => v (y, p.2)) p.1

theorem pushS_nrm {S : Type*} [Fintype S] (e : α → β) (he : Function.Injective e) (v : α × S → ℂ) :
    nrm (pushS e v) = nrm v := by
  unfold nrm
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact push_nrm e he (fun y => v (y, s))

/-- Restriction of a state with a spectator register along `e`: `(w ∘ e)`. -/
def restrictS {S : Type*} (e : α → β) (w : β × S → ℂ) : α × S → ℂ := fun p => w (e p.1, p.2)

theorem restrictS_pushS {S : Type*} (e : α → β) (he : Function.Injective e) (v : α × S → ℂ) :
    restrictS e (pushS e v) = v := by
  funext p
  exact push_apply e he _ p.1

/-- The oracle gate (query, sign, flag) on `β` after the embedding is the pushforward of the oracle gate of
the restricted function `f ∘ e` (no hypothesis on `e` is needed). -/
theorem oracle_push (χ : MulChar F ℂ) (e : α → β) (f : β → F) (v : α → ℂ) :
    LegCirc3.oracleFlagGateG χ f (push e v) = pushS e (LegCirc3.oracleFlagGateG χ (f ∘ e) v) := by
  funext ⟨x, b⟩
  unfold LegCirc3.oracleFlagGateG pushS push
  cases b
  · simp only [Bool.false_eq_true, if_false, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : e y = x
    · subst h; simp [Function.comp]
    · simp [h]
  · simp only [if_true]
    by_cases hx : f x = 0
    · simp only [hx, if_true]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h : e y = x
      · subst h; simp [Function.comp, hx]
      · simp [h]
    · simp only [hx, if_false]
      refine (Finset.sum_eq_zero fun y _ => ?_).symm
      by_cases h : e y = x
      · subst h; simp [Function.comp, hx]
      · simp [h]

end Embed

/-! ### The hyperplane circuit -/

section Hyper

open LegOdd

variable (χ : MulChar F ℂ) (ψ : AddChar F ℂ) {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
  (s : Fin (m + 1) → F) (D : F) (ν : Fin (m + 1) → F) (b : F)

/-- The embedding of the hyperplane `ν · x = b`: `y ↦ x₀ + P y` with the fixed basis `P` of `ν^⊥` and base
point `x₀` of `LegOdd`. -/
def hEmbed : (Fin m → F) → (Fin (m + 1) → F) := embed (basePt ν b) (pBasis ν)

theorem hEmbed_injective (hν : ν ≠ 0) : Function.Injective (hEmbed ν b) :=
  embed_injective _ (pBasis_spec hν).1

/-- The state of the data register before the query: uniform on the hyperplane, `q^{-m/2} Σ_{x ∈ H} |x⟩`
(the embedded uniform state of `F^m`). -/
def unifH : (Fin (m + 1) → F) → ℂ := push (hEmbed ν b) (LegCirc3.unifN F m)

/-- The query gate of `F^(m+1)` applied to the embedded state. -/
def queryH : (Fin (m + 1) → F) × Bool → ℂ :=
  LegCirc3.oracleFlagGateG χ (LegB.fval A s D) (unifH ν b)

theorem unifH_nrm (hν : ν ≠ 0) : nrm (unifH (F := F) (m := m) ν b) = 1 := by
  unfold unifH
  rw [push_nrm _ (hEmbed_injective ν b hν), LegCirc3.nrm_unifN]

theorem queryH_nrm (hν : ν ≠ 0) : nrm (queryH χ A s D ν b) = 1 := by
  unfold queryH
  rw [LegCirc3.oracleFlagGateG_nrm, unifH_nrm ν b hν]

/-- **The transfer of the first step.** The first state of the even circuit of dimension `m` with the
restricted quadric `(A_H, s_H, D_H)` is the query on `F^(m+1)` applied to the uniform state of the
hyperplane, read back through the embedding. -/
theorem state1_transfer (hA : A.IsSymm) (hdet : IsUnit A.det) (hν : ν ≠ 0) (hQ : LegE.Qstar A ν ≠ 0) :
    LegCirc3.state1 χ (rA A ν) (rS A s ν b) (rD A s D ν b) =
      restrictS (hEmbed ν b) (queryH χ A s D ν b) := by
  have hf : (LegB.fval A s D) ∘ hEmbed ν b = LegB.fval (rA A ν) (rS A s ν b) (rD A s D ν b) := by
    funext y
    exact restr_fval A s D hA hdet hν hQ b y
  unfold queryH unifH LegCirc3.state1
  rw [oracle_push, restrictS_pushS _ (hEmbed_injective ν b hν), hf]

/-- The query on `F^(m+1)` is the pushforward of the restricted query (the register is on the hyperplane). -/
theorem queryH_eq_push (hA : A.IsSymm) (hdet : IsUnit A.det) (hν : ν ≠ 0) (hQ : LegE.Qstar A ν ≠ 0) :
    queryH χ A s D ν b =
      pushS (hEmbed ν b) (LegCirc3.state1 χ (rA A ν) (rS A s ν b) (rD A s D ν b)) := by
  have hf : (LegB.fval A s D) ∘ hEmbed ν b = LegB.fval (rA A ν) (rS A s ν b) (rD A s D ν b) := by
    funext y
    exact restr_fval A s D hA hdet hν hQ b y
  unfold queryH unifH LegCirc3.state1
  rw [oracle_push, hf]

theorem unifH_on (y : Fin m → F) (hν : ν ≠ 0) :
    unifH ν b (hEmbed ν b y) = (isq F) ^ m := by
  unfold unifH
  rw [push_apply _ (hEmbed_injective ν b hν)]
  rfl

theorem unifH_off (hν : ν ≠ 0) (x : Fin (m + 1) → F) (hx : ν ⬝ᵥ x ≠ b) : unifH ν b x = 0 := by
  unfold unifH
  refine push_apply_of_not _ _ _ ?_
  have := mem_range_embed (pBasis_spec hν) (basePt_spec hν b) x
  unfold hEmbed
  exact fun h => hx (this.1 h)

variable (hχ : χ ≠ 1) (hq : χ.IsQuadratic) (hψ : ψ.IsPrimitive) (h2 : (2 : F) ≠ 0) (hm : Even m)
  (hA : A.IsSymm) (hdet : IsUnit A.det) (hν : ν ≠ 0) (hQ : LegE.Qstar A ν ≠ 0)
  (hDH : LegE.DH A s D ν b ≠ 0)

include hχ hq hψ h2 hm hA hdet hν hQ hDH in
/-- **Theorem 3, odd `n = m + 1`: the hyperplane circuit.** Under rank `P = n - 1` (`ν ≠ 0`, `P` a basis of
`ν^⊥`), `Q*(ν) ≠ 0` and `D_H ≠ 0`, the measurement distribution of the even circuit of dimension `m`
for the restricted quadric `(A_H, s_H, D_H)` is the odd-`n` model distribution `runProb` of that quadric. -/
theorem hyperplane_runProb (o : Option ((Fin m → F) × F)) :
    LegCirc3.measDist (LegCirc3.state4 χ ψ (rA A ν) (rS A s ν b) (rD A s D ν b)) o =
      LegModel.runProb ψ (rA A ν) (rS A s ν b) (rD A s D ν b) o := by
  have hD : rD A s D ν b ≠ 0 := by rw [rD_eq A s D hA hdet hν hQ b]; exact hDH
  exact LegCirc3.circuit_runProb χ hχ hq ψ hψ h2 hm (rA A ν) (rA_symm A hA ν) (rA_unit A hA hdet hν hQ)
    hD (rS A s ν b) o

include hχ hq hψ h2 hm hA hdet hν hQ hDH in
/-- The same distribution as the phase-1/phase-2 sampler `hpP` of the odd-`n` model, for the hyperplane
`ν i · x = b`. -/
theorem hyperplane_hpP {ν3 : Fin 3 → Fin (m + 1) → F} (i : Fin 3) (h0 : ν3 i ≠ 0)
    (hQ3 : LegE.Qstar A (ν3 i) ≠ 0) (hD3 : LegE.DH A s D (ν3 i) b ≠ 0) (o : LegModel.Outcome m F) :
    LegCirc3.measDist (LegCirc3.state4 χ ψ (rA A (ν3 i)) (rS A s (ν3 i) b) (rD A s D (ν3 i) b)) o =
      hpP ψ A s D ν3 i b o :=
  hyperplane_runProb χ ψ A s D (ν3 i) b hχ hq hψ h2 hm hA hdet h0 hQ3 hD3 o

include hχ hq hψ h2 hm hA hdet hν hQ hDH in
/-- **Summary.** The gate chain is norm preserving: the embedded query state has norm `1`, the restricted
first state is its read-back through the embedding, the final state has norm `1`, and the measurement
distribution is the model distribution. -/
theorem hyperplane_circuit :
    nrm (queryH χ A s D ν b) = 1 ∧
    LegCirc3.state1 χ (rA A ν) (rS A s ν b) (rD A s D ν b) = restrictS (hEmbed ν b) (queryH χ A s D ν b) ∧
    queryH χ A s D ν b = pushS (hEmbed ν b) (LegCirc3.state1 χ (rA A ν) (rS A s ν b) (rD A s D ν b)) ∧
    nrm (LegCirc3.state4 χ ψ (rA A ν) (rS A s ν b) (rD A s D ν b)) = 1 ∧
    ∀ o, LegCirc3.measDist (LegCirc3.state4 χ ψ (rA A ν) (rS A s ν b) (rD A s D ν b)) o =
      LegModel.runProb ψ (rA A ν) (rS A s ν b) (rD A s D ν b) o :=
  ⟨queryH_nrm χ A s D ν b hν, state1_transfer χ A s D ν b hA hdet hν hQ,
    queryH_eq_push χ A s D ν b hA hdet hν hQ,
    LegCirc3.state4_nrm χ ψ _ _ _ hψ,
    hyperplane_runProb χ ψ A s D ν b hχ hq hψ h2 hm hA hdet hν hQ hDH⟩

end Hyper

/-! ### Non-vacuity and failure without a hypothesis -/

section Content

open LegOdd

/-- **Non-vacuity.** Over `F = ZMod 5`, `n = 3` (`m = 2`), `A = 1`, `s = 0`, `D = 1`, `ν = (1,0,0)`, `b = 0`:
all hypotheses of `hyperplane_runProb` hold, the embedded query state has norm `1`, the distribution is the
model distribution, and the embedded uniform state is nonzero on the hyperplane and zero off it. -/
theorem hyperplane_content :
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    ∃ (χ : MulChar (ZMod 5) ℂ) (ψ : AddChar (ZMod 5) ℂ),
      χ ≠ 1 ∧ χ.IsQuadratic ∧ ψ.IsPrimitive ∧ (2 : ZMod 5) ≠ 0 ∧ Even 2 ∧
      (1 : Matrix (Fin 3) (Fin 3) (ZMod 5)).IsSymm ∧ IsUnit (1 : Matrix (Fin 3) (Fin 3) (ZMod 5)).det ∧
      (![1, 0, 0] : Fin 3 → ZMod 5) ≠ 0 ∧
      LegE.Qstar (1 : Matrix (Fin 3) (Fin 3) (ZMod 5)) ![1, 0, 0] ≠ 0 ∧
      LegE.DH (1 : Matrix (Fin 3) (Fin 3) (ZMod 5)) (0 : Fin 3 → ZMod 5) 1 ![1, 0, 0] 0 ≠ 0 ∧
      nrm (queryH χ (1 : Matrix (Fin 3) (Fin 3) (ZMod 5)) (0 : Fin 3 → ZMod 5) 1 ![1, 0, 0] 0) = 1 ∧
      (∀ o, LegCirc3.measDist (LegCirc3.state4 χ ψ
          (rA (1 : Matrix (Fin 3) (Fin 3) (ZMod 5)) ![1, 0, 0])
          (rS (1 : Matrix (Fin 3) (Fin 3) (ZMod 5)) (0 : Fin 3 → ZMod 5) ![1, 0, 0] 0)
          (rD (1 : Matrix (Fin 3) (Fin 3) (ZMod 5)) (0 : Fin 3 → ZMod 5) 1 ![1, 0, 0] 0)) o =
        LegModel.runProb ψ (rA (1 : Matrix (Fin 3) (Fin 3) (ZMod 5)) ![1, 0, 0])
          (rS (1 : Matrix (Fin 3) (Fin 3) (ZMod 5)) (0 : Fin 3 → ZMod 5) ![1, 0, 0] 0)
          (rD (1 : Matrix (Fin 3) (Fin 3) (ZMod 5)) (0 : Fin 3 → ZMod 5) 1 ![1, 0, 0] 0) o) ∧
      unifH (F := ZMod 5) (m := 2) ![1, 0, 0] 0 ![1, 0, 0] = 0 ∧
      unifH (F := ZMod 5) (m := 2) ![1, 0, 0] 0 (hEmbed (m := 2) ![1, 0, 0] 0 0) ≠ 0 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨χ, ψ, hχ, hq, hψ, h2, -, hA, hdet, -⟩ := LegB.content_hypotheses
  have hν : (![1, 0, 0] : Fin 3 → ZMod 5) ≠ 0 := by
    intro h; have := congrFun h 0; simp at this
  have hQ : LegE.Qstar (1 : Matrix (Fin 3) (Fin 3) (ZMod 5)) ![1, 0, 0] ≠ 0 := by
    simp [LegE.Qstar, dotProduct, Fin.sum_univ_three]
  have hDH : LegE.DH (1 : Matrix (Fin 3) (Fin 3) (ZMod 5)) (0 : Fin 3 → ZMod 5) 1 ![1, 0, 0] 0 ≠ 0 := by
    simp [LegE.DH, LegE.Qstar, dotProduct, Fin.sum_univ_three]
  have hA3 : (1 : Matrix (Fin 3) (Fin 3) (ZMod 5)).IsSymm := Matrix.isSymm_one
  have hdet3 : IsUnit (1 : Matrix (Fin 3) (Fin 3) (ZMod 5)).det := by simp
  have hcirc := hyperplane_circuit χ ψ (1 : Matrix (Fin 3) (Fin 3) (ZMod 5)) (0 : Fin 3 → ZMod 5) 1
    ![1, 0, 0] 0 hχ hq hψ h2 ⟨1, rfl⟩ hA3 hdet3 hν hQ hDH
  refine ⟨χ, ψ, hχ, hq, hψ, h2, ⟨1, rfl⟩, hA3, hdet3, hν, hQ, hDH, hcirc.1, hcirc.2.2.2.2, ?_, ?_⟩
  · refine unifH_off _ _ hν _ ?_
    simp [dotProduct, Fin.sum_univ_three]
  · rw [unifH_on _ _ _ hν]
    have hc : (0 : ℝ) < Fintype.card (ZMod 5) := by exact_mod_cast Fintype.card_pos
    unfold LegCirc.isq
    exact pow_ne_zero _ (inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hc).ne'))

/-- **Without injectivity of the embedding (rank `P < n - 1`) the embedding gate is not an isometry.**
For `n = m = 1`, `x₀ = 0`, `P = 0` the uniform state of norm `1` goes to a state of squared norm `q`. -/
theorem embed_fails_without_rank :
    nrm (push (embed (0 : Fin 1 → F) (0 : Matrix (Fin 1) (Fin 1) F)) (LegCirc3.unifN F 1)) =
      (Fintype.card F : ℝ) := by
  have hc : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hpt : ∀ x : Fin 1 → F, push (embed (0 : Fin 1 → F) (0 : Matrix (Fin 1) (Fin 1) F))
      (LegCirc3.unifN F 1) x = if x = 0 then (Fintype.card F : ℂ) * (isq F) else 0 := by
    intro x
    unfold push embed
    simp only [Matrix.zero_mulVec, add_zero, LegCirc3.unifN, pow_one]
    by_cases hx : x = 0
    · simp [hx]
    · simp [hx, Ne.symm hx]
  unfold nrm
  simp_rw [hpt]
  rw [Finset.sum_eq_single (0 : Fin 1 → F)]
  · simp only [if_true, map_mul, Complex.normSq_natCast, LegCirc.normSq_isq]
    field_simp
  · intro x _ hx; simp [hx]
  · simp

/-- **Without `Q*(ν) ≠ 0` the restricted quadric is degenerate**: the Gram matrix `A_H = Pᵀ A P` is singular,
so the even circuit does not apply. -/
theorem restricted_singular {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) F} (hA : A.IsSymm)
    (hdet : IsUnit A.det) {ν : Fin (n + 1) → F} (hν : ν ≠ 0) (hQ : LegE.Qstar A ν = 0) :
    ¬ IsUnit (rA A ν).det := by
  intro h
  exact (LegE.perp_gram_det_iff hA hdet hν (pBasis_spec hν)).1 h hQ

/-- The case `Q*(ν) = 0` occurs: `F = ZMod 5`, `A = 1`, `ν = (1, 2)`. -/
theorem restricted_singular_instance :
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    (![1, 2] : Fin 2 → ZMod 5) ≠ 0 ∧ LegE.Qstar (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) ![1, 2] = 0 ∧
      ¬ IsUnit (rA (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) ![1, 2]).det := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hν : (![1, 2] : Fin 2 → ZMod 5) ≠ 0 := by
    intro h; have := congrFun h 0; simp at this
  have hQ : LegE.Qstar (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) ![1, 2] = 0 := by
    have h5 : (5 : ZMod 5) = 0 := ZMod.natCast_self 5
    simp only [LegE.Qstar, inv_one, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two]
    simp
    linear_combination h5
  exact ⟨hν, hQ, restricted_singular Matrix.isSymm_one (by simp) hν hQ⟩

end Content

#print axioms embed_injective
#print axioms hEmbed_injective
#print axioms mem_range_embed
#print axioms push_nrm
#print axioms pushS_nrm
#print axioms oracle_push
#print axioms state1_transfer
#print axioms queryH_eq_push
#print axioms hyperplane_runProb
#print axioms hyperplane_hpP
#print axioms hyperplane_circuit
#print axioms hyperplane_content
#print axioms embed_fails_without_rank
#print axioms restricted_singular
#print axioms restricted_singular_instance

end LegCirc4
