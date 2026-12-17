import U01Y_Tours
import U01C3_Main
import U01C3_DP

/-!
Lean: cost model with named primitive costs.
The primitives are walk summands, addition, zero testing, decoding a
start and a colouring, reflection and register widths.
-/

namespace U01Y
noncomputable section
open Finset U01CM U01C3 U01C8
open scoped Classical

variable {n : ℕ}

abbrev Labels (n a l : ℕ) :=
  Sym2 (Fin n) ⊕ (Fin n × Fin (a + 1)) ⊕ (Sym2 (Fin n) × Fin (l + 1))

def shorten (a l : ℕ) : Var (Fin n) → Labels n a l
  | .inl e => .inl e
  | .inr (.inl (v,j)) => .inr (.inl (v, ⟨min j a, by omega⟩))
  | .inr (.inr (e,j)) => .inr (.inr (e, ⟨min j l, by omega⟩))

def expand {a l : ℕ} : Labels n a l → Var (Fin n)
  | .inl e => .inl e
  | .inr (.inl (v,j)) => .inr (.inl (v,j.val))
  | .inr (.inr (e,j)) => .inr (.inr (e,j.val))

abbrev number (n a l : ℕ) := Fintype.card (Labels n a l)

def indexVar (a l : ℕ) : Var (Fin n) → Fin (number n a l) :=
  (Fintype.equivFin (Labels n a l)) ∘ shorten a l

def pathPoly (F : Type) [Field F] (G : SimpleGraph (Fin n)) (k a l : ℕ)
    (s : Fin n) (S : Finset (Fin n)) :=
  MvPolynomial.rename (indexVar a l) (Rpoly F G s S k a l)

/-- Restoring indices preserves every edge and labelled position of a term. -/
theorem restore (F : Type) [Field F] (G : SimpleGraph (Fin n)) (k a l : ℕ)
    (s : Fin n) (S : Finset (Fin n)) :
    MvPolynomial.rename (expand ∘ (Fintype.equivFin (Labels n a l)).symm)
      (pathPoly F G k a l s S) = Rpoly F G s S k a l := by
  rw [pathPoly, MvPolynomial.rename_rename]
  unfold Rpoly
  rw [map_sum]
  apply sum_congr rfl
  intro t ht
  have hv := mem_terms_iff.mp ht
  rw [monomial_mu]
  simp only [map_mul, map_prod, MvPolynomial.rename_X, Function.comp_apply, indexVar,
    Equiv.symm_apply_apply]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine congrArg₂ (· * ·) ?_ ?_
    · rfl
    · apply prod_congr rfl
      intro i hi
      have h := hv.2.2.2.2.1.1 i hi
      simp [shorten, expand, min_eq_left h.le]
  · apply prod_congr rfl
    intro i hi
    have h := hv.2.2.2.2.2.1 i hi
    simp [shorten, expand, min_eq_left h.le]

theorem path_evaluation (F : Type) [Field F] [CharP F 2] (G : SimpleGraph (Fin n))
    (k a l : ℕ) (s : Fin n) (S : Finset (Fin n)) (x : Fin (number n a l) → F) :
    MvPolynomial.eval x (pathPoly F G k a l s S) =
      ∑ I ∈ (range a).powerset, ∑ J ∈ (range l).powerset,
        MvPolynomial.eval x (MvPolynomial.rename (indexVar a l) (DPpoly F G s S k a l I J)) := by
  rw [pathPoly, Rpoly_eq_sum_DP]
  simp only [map_sum]

theorem path_half (F : Type) [Field F] [Fintype F] [CharP F 2] (G : SimpleGraph (Fin n))
    (k a l : ℕ) (s : Fin n) (S : Finset (Fin n)) (ha : AdmPath G s S k a l)
    (hf : 2 * (k - 1 + a + l) ≤ Fintype.card F) :
    Fintype.card (Fin (number n a l) → F) ≤
      2 * (univ.filter fun x => MvPolynomial.eval x (pathPoly F G k a l s S) ≠ 0).card := by
  have hne : pathPoly F G k a l s S ≠ 0 := by
    intro hz
    apply Rpoly_ne_zero F G s S k a l ha
    rw [← restore F G k a l s S, hz, MvPolynomial.rename_zero]
  have hd : (pathPoly F G k a l s S).totalDegree ≤ k - 1 + a + l :=
    (MvPolynomial.totalDegree_rename_le _ _).trans (totalDegree_Rpoly_le F G s S k a l)
  have he := nonrootFrac_ge_half _ hne (by omega)
  unfold nonrootFrac at he
  rw [Fintype.piFinset_univ] at he
  have hp : (0 : ℚ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ (by positivity)] at he
  rw [Fintype.card_fun, Fintype.card_fin]
  have hr : (Fintype.card F : ℚ) ^ number n a l ≤
      2 * ((univ.filter fun x => MvPolynomial.eval x (pathPoly F G k a l s S) ≠ 0).card : ℚ) :=
    by linarith
  exact_mod_cast hr

def pathMarks (F : Type) [Field F] [Fintype F] (G : SimpleGraph (Fin n)) (k a l : ℕ) :=
  univ.filter fun z : (Fin n × Finset (Fin n)) × (Fin (number n a l) → F) =>
    MvPolynomial.eval z.2 (pathPoly F G k a l z.1.1 z.1.2) ≠ 0

def pathSearch (F : Type) [Field F] [Fintype F] (G : SimpleGraph (Fin n)) (k a l : ℕ) :=
  pack (univ ×ˢ univ) (pathMarks F G k a l)

theorem path_density (F : Type) [Field F] [Fintype F] [CharP F 2]
    (G : SimpleGraph (Fin n)) (k a l : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (ha : a + 1 ≤ k) (hf : 2 * (k - 1 + a + l) ≤ Fintype.card F) :
    Promise (pathSearch F G k a l)
      (((((a + 1).choose (k - a - l) * (k - a - 1).choose l : ℕ) : ℝ) / 2 ^ k) / (n + 1))
      (HasKPath G k) := by
  constructor
  · intro hn
    have hz : pathMarks F G k a l = ∅ := by
      ext z
      simp [pathMarks, pathPoly, sieve_sound F G hn]
    rw [pathSearch, hz]; exact pack_empty _
  · rintro ⟨π, hπ, hadj⟩
    let s := π ⟨0, hk⟩
    let A := ({s} : Finset (Fin n)) ×ˢ admSets π a l
    have hA : A.card = 2 ^ (n - k) * ((a + 1).choose (k - a - l) *
        (k - a - 1).choose l) := by
      simp [A, card_admSets_closed hπ a l ha]
    have hn : Nonempty (Fin n) := ⟨s⟩
    refine fiber_density univ A (pathMarks F G k a l) univ_nonempty
      (fun z _ => mem_product.mpr ⟨mem_univ _, mem_univ _⟩) (by positivity) ?_ ?_
    · rw [card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, hA]
      push_cast
      have he : (2 : ℝ) ^ n = 2 ^ (n - k) * 2 ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkn]
      rw [he, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      calc
        _ = 2 ^ (n - k) * (((a + 1).choose (k - a - l) : ℝ) *
            (k - a - 1).choose l) * n := by field_simp <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · rintro ⟨u, S⟩ hu
      obtain ⟨hus, hS⟩ := mem_product.mp hu
      have he : u = s := mem_singleton.mp hus
      subst u
      have hpair := (mem_filter.mp hS).2
      have hadm : AdmPath G s S k a l := by
        refine ⟨π, hπ, ⟨fun i hi => ?_, hadj⟩, hpair⟩
        exact congrArg π (Fin.ext hi)
      have eq : (univ.filter fun x => ((s, S), x) ∈ pathMarks F G k a l) =
          (univ.filter fun x => MvPolynomial.eval x (pathPoly F G k a l s S) ≠ 0) := by
        ext x
        simp [pathMarks]
      rw [eq]
      exact path_half F G k a l s S hadm hf

def pathTest (G : SimpleGraph (Fin n)) (k : ℕ) :=
  if 6 ≤ k ∧ k ≤ n then
    pathSearch (data k k).F G k (3 * (k / 6) + aOf (k % 6)) (k / 6)
  else direct (HasKPath G k)

theorem path_promise (G : SimpleGraph (Fin n)) (k : ℕ) :
    Promise (pathTest G k) (U01CM.path n k).P (HasKPath G k) := by
  unfold pathTest U01CM.path
  by_cases hk : 6 ≤ k ∧ k ≤ n
  · simp only [if_pos hk]
    have hf : fieldMin k k ≤ Fintype.card (data k k).F := by
      rw [(data k k).size]; exact Nat.le_pow_clog (by norm_num) _
    unfold fieldMin at hf
    have he := path_density (data k k).F G k (3 * (k / 6) + aOf (k % 6)) (k / 6)
      (by omega) hk.2 (by unfold aOf; omega) (by unfold aOf; omega)
    simp only [Pprob, Qnum_eq, Nat.div_add_mod]
    exact he
  · simp only [if_neg hk]
    exact direct_promise _

/-- Undirected paths on k vertices, with the starting vertex in the register. -/
theorem C3 {c : Parts} (a d : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ)
    (h : Costs c (poly a d n)) (hb : U01Y.BBHT (pathTest G k) (U01CM.path n k).P) :
    Decision (pathTest G k) (U01CM.path n k).P (HasKPath G k) ∧
    queries (U01CM.path n k).P 3 ≤ (pathCost (allowance c) n k).queries ∧
    Fits (pathCost (allowance c) n k) (poly a d n) 3 (U01CM.path n k).P
      (pathFactor n k * newBase ^ k) := by
  obtain ⟨hp, hu, _⟩ := path_bound n k
  obtain ⟨hs, ha, hd⟩ := costs_spec h
  exact ⟨decision_of_promise hp hu (path_promise G k) hb,
    query_bound c _ _ hp hu, U01CM.C3 a d n k hs ha hd⟩

end
end U01Y
