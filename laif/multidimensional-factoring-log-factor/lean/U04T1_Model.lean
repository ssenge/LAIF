import Mathlib
import U04T1_Runs
import MultiFactorSBHyp
namespace U04T1

open Finset MultiFactor
open scoped Classical

set_option linter.unusedSectionVars false

/-- `w` is within Euclidean distance `δ` of `v` modulo `ℤ^D`. -/
def NearMod {D : ℕ} (δ : ℝ) (w v : Fin D → ℝ) : Prop :=
  ∃ z : Fin D → ℤ, Real.sqrt (∑ i, (w i - v i - (z i : ℝ)) ^ 2) < δ

lemma NearMod.mono {D : ℕ} {δ δ' : ℝ} (h : δ ≤ δ') {w v : Fin D → ℝ} (hn : NearMod δ w v) :
    NearMod δ' w v := by
  obtain ⟨z, hz⟩ := hn; exact ⟨z, lt_of_lt_of_le hz h⟩

/-- `emb : C → ℝ^D` enumerates, without repetition, representatives of the cosets of
`ℤ^D` in the dual lattice `L* = {t ∈ ℝ^D : ⟨t, ℓ⟩ ∈ ℤ for all ℓ ∈ L}`, i.e. `C ≅ L*/ℤ^D`. -/
def IsDualTransversal {D : ℕ} {C : Type*} (L : AddSubgroup (Fin D → ℤ)) (emb : C → Fin D → ℝ) : Prop :=
  (∀ c, ∀ ℓ ∈ L, ∃ z : ℤ, ∑ i, emb c i * (ℓ i : ℝ) = z) ∧
  (∀ t : Fin D → ℝ, (∀ ℓ ∈ L, ∃ z : ℤ, ∑ i, t i * (ℓ i : ℝ) = z) →
    ∃! c : C, ∃ z : Fin D → ℤ, t = fun i => emb c i + (z i : ℝ))

/-- The output of a quantum sampling circuit together with its resource counts: a finite set `C`
of cosets of `L*/ℤ^D`, a finite set `Out` of measurement outcomes decoded to points `dec w` of `ℝ^D`,
and a joint law `joint` of (coset, outcome) whose coset marginal is uniform and under which the
decoded outcome is within `δ` of the coset except with probability at most `ρ`. -/
structure QSampler (D : ℕ) (L : AddSubgroup (Fin D → ℤ)) (δ ρ : ℝ) where
  Cτ : Type
  [fC : Fintype Cτ]
  emb : Cτ → Fin D → ℝ
  Out : Type
  [fO : Fintype Out]
  joint : Cτ → Out → ℝ
  dec : Out → Fin D → ℝ
  gates : ℕ
  qubits : ℕ
  transversal : IsDualTransversal L emb
  nonneg : ∀ c w, 0 ≤ joint c w
  marg : ∀ c, ∑ w, joint c w = 1 / (Fintype.card Cτ : ℝ)
  fail_le : ∑ c, ∑ w, (if NearMod δ (dec w) (emb c) then 0 else joint c w) ≤ ρ

attribute [instance] QSampler.fC QSampler.fO

namespace QSampler

variable {D : ℕ} {L : AddSubgroup (Fin D → ℤ)} {δ ρ : ℝ} (S : QSampler D L δ ρ)

/-- The law of one measurement outcome. -/
noncomputable def q (w : S.Out) : ℝ := ∑ c, S.joint c w

lemma card_pos : 0 < Fintype.card S.Cτ := by
  obtain ⟨c, _⟩ := (S.transversal.2 0 (fun ℓ _ => ⟨0, by simp⟩)).exists
  exact Fintype.card_pos_iff.mpr ⟨c⟩

lemma q_nonneg (w : S.Out) : 0 ≤ S.q w := Finset.sum_nonneg fun c _ => S.nonneg c w

lemma q_sum : ∑ w, S.q w = 1 := by
  unfold q
  rw [Finset.sum_comm]
  simp_rw [S.marg]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have := S.card_pos
  have h : (Fintype.card S.Cτ : ℝ) ≠ 0 := by exact_mod_cast this.ne'
  field_simp

end QSampler

/-- A basis of the lattice `Λ ⊂ ℤ^D`: linearly independent over `ℝ`, generating `Λ`. -/
def IsLatBasis {D : ℕ} (Bl : List (Fin D → ℤ)) (Λ : AddSubgroup (Fin D → ℤ)) : Prop :=
  LinearIndependent ℝ (fun i : Fin Bl.length => fun j : Fin D => ((Bl[i] j : ℤ) : ℝ)) ∧
  ∀ v, v ∈ Λ ↔ ∃ a : Fin Bl.length → ℤ, v = ∑ i, a i • Bl[i]

/-- Euclidean norm of an integer vector. -/
noncomputable def enorm {D : ℕ} (ℓ : Fin D → ℤ) : ℝ := Real.sqrt (∑ i, ((ℓ i : ℤ) : ℝ) ^ 2)

/-- [4, Lemma 2] (classical post-processing of the quantum samples, in the form used in the proof of
Theorem 1). There is a classical procedure `post` which, given `m ≥ D + 4` points `w_1, ..., w_m`
of `ℝ^D` and the parameters `T, δ`, outputs a basis of a lattice `Λ`, such that for every lattice
`L ⊂ ℤ^D` of finite index `det L < 2^{D²}` and for the explicit inequality
`δ^{-1}(4 det L)^{-1/m}/6 > 2^{(D+m)/2}(D+m)^{1/2}(m+1)^{1/2} T`, there is an event `EV` on `m` independent
uniform cosets `v_i` of `L*/ℤ^D` of probability at least `1/4` such that, whenever all `w_i` are within `δ` of `v_i`
modulo `ℤ^D`, the output is a basis of a sublattice `Λ ⊂ L` containing every vector of `L` of Euclidean
norm at most `T`. -/
def R9Post (post : (D m : ℕ) → ℝ → ℝ → (Fin m → Fin D → ℝ) → Option (List (Fin D → ℤ))) : Prop :=
    ∀ (D m : ℕ) (T δ : ℝ) (L : AddSubgroup (Fin D → ℤ)), D + 4 ≤ m → 0 < δ → 0 < T → L.index ≠ 0 →
      (L.index : ℝ) < 2 ^ (D ^ 2) →
      2 ^ (((D : ℝ) + m) / 2) * Real.sqrt ((D : ℝ) + m) * Real.sqrt ((m : ℝ) + 1) * T <
        δ⁻¹ * ((4 * (L.index : ℝ)) ^ (-(1 / (m : ℝ)))) / 6 →
      ∀ (C : Type) [Fintype C] (emb : C → Fin D → ℝ), IsDualTransversal L emb →
        ∃ EV : Finset (Fin m → C), Fintype.card C ^ m ≤ 4 * EV.card ∧
          ∀ v ∈ EV, ∀ w : Fin m → Fin D → ℝ, (∀ i, NearMod δ (w i) (emb (v i))) →
            ∃ (Bl : List (Fin D → ℤ)) (Λ : AddSubgroup (Fin D → ℤ)), post D m T δ w = some Bl ∧
              IsLatBasis Bl Λ ∧ Λ ≤ L ∧ ∀ ℓ ∈ L, enorm ℓ ≤ T → ℓ ∈ Λ

/-- [4, Lemma 2], existence of the procedure `post`. -/
def R9 : Prop :=
  ∃ post : (D m : ℕ) → ℝ → ℝ → (Fin m → Fin D → ℝ) → Option (List (Fin D → ℤ)), R9Post post

end U04T1
