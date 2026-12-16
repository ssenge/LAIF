import Mathlib
import U03T1_Cited

/-!
# The algorithm: stages and their laws

The reduction stage, two axis solves, and the search over the direction `r = c₂/b₁`.
-/

namespace UnitriHSP
open U03T1
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

/-- `Φ_r` as a homomorphism from `F_p⁴ ⋊_{M_(1,1)} Z_p`. -/
def PhiHom (r : ZMod p) : Gd p 1 1 →* U4 p where
  toFun x := Phi r (x.v, x.k)
  map_one' := by
    ext <;> simp [Phi, Gd.one_v, Gd.one_k] <;> rfl
  map_mul' x y := Phi_mul r (x.v, x.k) (y.v, y.k)

theorem PhiHom_apply (r : ZMod p) (x : Gd p 1 1) : PhiHom r x = Phi r (x.v, x.k) := rfl

theorem PhiHom_injective {r : ZMod p} (hr : r ≠ 0) : Function.Injective (PhiHom r) := by
  intro x y h
  have := Phi_injective r hr h
  exact Gd.ext (congrArg Prod.fst this) (congrArg Prod.snd this)

theorem PhiHom_range {r : ZMod p} (hr : r ≠ 0) : (PhiHom r).range = line r := by
  ext g
  rw [MonoidHom.mem_range, mem_line]
  constructor
  · rintro ⟨x, rfl⟩
    exact rfl
  · intro h
    obtain ⟨⟨v, k⟩, hx⟩ := (Phi_range r hr g).mp (by exact h)
    exact ⟨⟨v, k⟩, hx⟩

theorem Fsub_smul (δ : ZMod p × ZMod p) {c : ZMod p} (hc : c ≠ 0) : Fsub (c • δ) = Fsub δ := by
  ext g
  rw [mem_Fsub, mem_Fsub]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t * c, by rw [ht, smul_smul]⟩
  · rintro ⟨t, ht⟩
    exact ⟨t * c⁻¹, by rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one, ht]⟩

theorem ThetaHom_range_eq (u w : ZMod p) (hδ : AxisOrDiag u w) : (Gd.ThetaHom u w).range = Fsub (u, w) := by
  ext g
  rw [MonoidHom.mem_range]
  exact ((Gd.ThetaHom_range hδ g).symm)

theorem ThetaHom_injective' (u w : ZMod p) (hδ : AxisOrDiag u w) : Function.Injective (Gd.ThetaHom u w) := by
  apply Gd.ThetaHom_injective
  rcases hδ with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
  · exact Or.inl (by rw [h1]; exact one_ne_zero)
  · exact Or.inr (by rw [h2]; exact one_ne_zero)
  · exact Or.inl (by rw [h1]; exact one_ne_zero)

/-! ### Primitives and the algorithm -/

/-- The procedures supplied by the cited statements, and the cap on search applications. -/
structure Prims (p : ℕ) [Fact p.Prime] (m : ℕ) where
  red : (U4 p → (Fin m → Bool)) → Box (RedOut p)
  W10 : (Gd p 1 0 → (Fin m → Bool)) → Box (List (Gd p 1 0))
  W01 : (Gd p 0 1 → (Fin m → Bool)) → Box (List (Gd p 0 1))
  W11 : (Gd p 1 1 → (Fin m → Bool)) → Box (List (Gd p 1 1))
  qs : ∀ n : ℕ, NeZero n → (Fin n → ℝ) → Law (ℕ × Fin n)
  uu : ℕ
  cap : ℝ

/-- The solver of a list of hidden-subgroup procedures, as a law on lists of elements of `U₄`. -/
noncomputable def solveL {u w : ZMod p} (W : (Gd p u w → Fin m → Bool) → Box (List (Gd p u w)))
    (uu : ℕ) (f : U4 p → (Fin m → Bool)) (Ψ : Gd p u w →* U4 p) : Law (List (U4 p)) :=
  solve (fun g => (W g).law) uu f Ψ

/-- A list contains an element outside the known part. -/
def Escapes (K : Subgroup (U4 p)) (L : List (U4 p)) : Prop := ∃ x ∈ L, x ∉ K

/-- Bit length of a residue modulo `p`. -/
def ell (p : ℕ) : ℕ := Nat.clog 2 p

variable (P : Prims p m)

attribute [local instance] Classical.propDecidable

/-- The flag of the search circuit at register value `i`. -/
noncomputable def flagLaw (K : Subgroup (U4 p)) (f : U4 p → (Fin m → Bool)) (i : ℕ) : Law Bool :=
  if 1 ≤ i ∧ i < p then
    (solveL P.W11 P.uu f (PhiHom (i : ZMod p))).map (fun L => @decide (Escapes K L) (Classical.propDecidable _))
  else Law.pure false

/-- Flag probabilities. -/
noncomputable def wfun (K : Subgroup (U4 p)) (f : U4 p → (Fin m → Bool)) : Fin (2 ^ ell p) → ℝ :=
  fun i => (flagLaw P K f i.val).pr (fun b => b = true)

/-- Step 2: search, then one solve at the selected direction. -/
noncomputable def step2 (gens : List (U4 p)) (K : Subgroup (U4 p)) (f : U4 p → (Fin m → Bool)) :
    Law (List (U4 p)) :=
  (P.qs (2 ^ ell p) ⟨pow_ne_zero _ (by norm_num)⟩ (wfun P K f)).bind fun z =>
    if (z.1 : ℝ) ≤ P.cap then
      (solveL P.W11 P.uu f (PhiHom (z.2.val : ZMod p))).map (fun L => gens ++ L)
    else Law.pure gens

/-- Step 1, second axis. -/
noncomputable def stage1b (gens : List (U4 p)) (K : Subgroup (U4 p)) (f : U4 p → (Fin m → Bool)) :
    Law (List (U4 p)) :=
  (solveL P.W01 P.uu f (Gd.ThetaHom 0 1)).bind fun L =>
    if Escapes K L then Law.pure (gens ++ L) else step2 P gens K f

/-- Step 1, first axis. -/
noncomputable def stage1a (gens : List (U4 p)) (K : Subgroup (U4 p)) (f : U4 p → (Fin m → Bool)) :
    Law (List (U4 p)) :=
  (solveL P.W10 P.uu f (Gd.ThetaHom 1 0)).bind fun L =>
    if Escapes K L then Law.pure (gens ++ L) else stage1b P gens K f

/-- The whole algorithm. -/
noncomputable def algLaw (f : U4 p → (Fin m → Bool)) : Law (List (U4 p)) :=
  (P.red f).law.bind fun s =>
    match s with
    | .done L => Law.pure L
    | .cyc => stage1a P [] ⊥ f
    | .pair h1 => stage1a P [h1] (Subgroup.zpowers h1) f

end UnitriHSP
