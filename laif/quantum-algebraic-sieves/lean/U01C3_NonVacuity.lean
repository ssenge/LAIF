import Mathlib
import U01C3_Main
import U01C3_DP

/-!
# Instances for the `k`-path sieve

A concrete graph (the path on six vertices), a concrete partition with three vertices in `V1`
and one step inside `V2`, and a field with 32 elements of characteristic two.
-/

open Finset

namespace U01C3

open scoped Classical

/-- Three of the six path vertices. -/
def V1ex : Finset (Fin 6) := {0, 3, 5}

theorem A_ex : (Aset V1ex (id : Fin 6 → Fin 6)).card = 3 := by
  unfold Aset V1ex
  decide +revert

theorem B_ex : (Bset V1ex (id : Fin 6 → Fin 6)).card = 1 := by
  unfold Bset Steps edge V1ex nx
  decide +revert

theorem adj_ex : ∀ i ∈ Steps 6, (SimpleGraph.pathGraph 6).Adj (id i) (id (nx i)) := by
  unfold Steps nx
  simp only [SimpleGraph.pathGraph_adj]
  decide +revert

/-- The path on six vertices has an admissible path from `0`. -/
theorem adm_ex : AdmPath (SimpleGraph.pathGraph 6) (0 : Fin 6) V1ex 6 3 1 :=
  ⟨id, Function.injective_id, ⟨fun i hi => by ext; simpa using hi, adj_ex⟩, A_ex, B_ex⟩

theorem hasKPath_ex : HasKPath (SimpleGraph.pathGraph 6) 6 :=
  ⟨id, Function.injective_id, adj_ex⟩

/-- The graph without edges has no path with six vertices. -/
theorem noKPath_ex : ¬ HasKPath (⊥ : SimpleGraph (Fin 6)) 6 := by
  rintro ⟨w, -, hw⟩
  have := hw ⟨0, by norm_num⟩ (by simp [Steps])
  simp at this

/-- With an admissible partition the polynomial of the run is nonzero. -/
theorem Rpoly_ex_ne (F : Type*) [Field F] [CharP F 2] :
    Rpoly F (SimpleGraph.pathGraph 6) (0 : Fin 6) V1ex 6 3 1 ≠ 0 :=
  Rpoly_ne_zero F _ _ _ _ _ _ adm_ex

/-- The subset-sum formula for the run polynomial is nonzero on the instance. -/
theorem DP_sum_ex_ne (F : Type*) [Field F] [CharP F 2] :
    ∑ I ∈ (range 3).powerset, ∑ J ∈ (range 1).powerset,
      DPpoly F (SimpleGraph.pathGraph 6) (0 : Fin 6) V1ex 6 3 1 I J ≠ 0 := by
  rw [← Rpoly_eq_sum_DP]
  exact Rpoly_ex_ne F

/-- Without a path the polynomial is zero for every partition. -/
theorem Rpoly_ex_zero (F : Type*) [Field F] [CharP F 2] (V1 : Finset (Fin 6)) :
    Rpoly F (⊥ : SimpleGraph (Fin 6)) (0 : Fin 6) V1 6 3 1 = 0 :=
  sieve_sound F _ noKPath_ex _ _ _ _

/-- The soundness conclusion fails if the hypothesis "no path" is dropped. -/
theorem sound_needs_noPath (F : Type*) [Field F] [CharP F 2] :
    ¬ (∀ (G : SimpleGraph (Fin 6)) (V1 : Finset (Fin 6)),
      Rpoly F G (0 : Fin 6) V1 6 3 1 = 0) := by
  intro h
  exact Rpoly_ex_ne F (h _ _)

/-- A finite field of characteristic two with 32 elements. -/
theorem field_ex : ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F 2),
    2 * (6 - 1 + 3 + 1) ≤ Fintype.card F := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fintype (GaloisField 2 5) := Fintype.ofFinite _
  refine ⟨GaloisField 2 5, inferInstance, inferInstance, inferInstance, ?_⟩
  have := GaloisField.card 2 5 (by norm_num)
  rw [Nat.card_eq_fintype_card] at this
  rw [this]; norm_num

/-- The search bound hypothesis is satisfiable. -/
theorem searchBound_ex : SearchBound (fun N t => 1 * Real.sqrt ((N : ℝ) / t)) 1 :=
  fun _ _ _ _ => le_rfl

/-- Without the search bound, the cost conclusion fails: an enormous iteration count. -/
theorem cost_needs_searchBound :
    ¬ ((fun _ _ : ℕ => (10 : ℝ) ^ 9) 1 1 * 2 ^ (4 * 1 + aOf 0) ≤
      10 * (1 : ℝ) * Real.sqrt 6 * (3 * ((1 : ℕ) : ℝ) + 1) * Real.sqrt ((8 / 3) ^ (6 * 1 + 0))) := by
  have h6 : Real.sqrt 6 ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h8 : Real.sqrt (((8 : ℝ) / 3) ^ (6 * 1 + 0)) ≤ 19 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  intro h
  simp only [aOf] at h
  norm_num at h
  nlinarith [Real.sqrt_nonneg 6, Real.sqrt_nonneg (((8 : ℝ) / 3) ^ 6)]

/-- Six positions with three ones, three twos and one adjacent pair of twos: twelve colourings. -/
example : Tc 6 3 1 = 12 := by
  have h := count_words 3 3 1
  simp [Tcl] at h
  rw [h]; decide

end U01C3
