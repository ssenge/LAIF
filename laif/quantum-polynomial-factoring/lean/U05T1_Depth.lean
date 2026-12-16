import Mathlib
import PolyFactor
/-!
# Depth of the recursion tree of the distinct-degree factorization

A node of the recursion carries the order `d` of a power `sigma^s` of the Frobenius map modulo the current factor,
the integer `s`, and the list of irreducible degrees of the factor. A child arises in one of two ways: either `s`
is kept and every prime exponent of `d` drops, or `s` at least doubles. The order of a child always divides the
order of its parent. From this we prove that the depth is at most `2 * log2 n`, and that the levels of the tree are
valid levels in the sense of `PolyFactor.ValidLevel`.
-/
namespace U05T1
open PolyFactor

/-- A node of the recursion tree: order `d`, multiplier `s`, irreducible degrees `degs`, children `kids`. -/
inductive RT where
  | mk (d s : ℕ) (degs : List ℕ) (kids : List RT) : RT

namespace RT
def d : RT → ℕ | .mk d _ _ _ => d
def s : RT → ℕ | .mk _ s _ _ => s
def degs : RT → List ℕ | .mk _ _ g _ => g
def kids : RT → List RT | .mk _ _ _ k => k
end RT

/-- One recursion step from a parent with order `d` and multiplier `s` to a child with order `d'` and
multiplier `s'`: the parent has a nontrivial order, the child order divides the parent order, and either `s` is
kept and the exponent of every prime of `d` drops, or `s' ≥ 2 s`. -/
def EdgeOk (d s d' s' : ℕ) : Prop :=
  1 < d ∧ d' ∣ d ∧
    ((s' = s ∧ ∀ p ∈ d.primeFactors, d'.factorization p + 1 ≤ d.factorization p) ∨ 2 * s ≤ s')

/-- A well-formed recursion tree for `n` and `t`: positive multipliers at most `n`, nonempty lists of degrees
greater than `t`, the order divides the lcm of the degrees, the degrees of the children form a sub-multiset of
the degrees of the parent, and every edge is a valid step. -/
inductive Wf (n t : ℕ) : RT → Prop
  | mk {d s : ℕ} {degs : List ℕ} {kids : List RT} :
      0 < s → s ≤ n → degs ≠ [] → (∀ x ∈ degs, t < x) → d ∣ lcmList degs →
      (kids.map RT.degs).flatten.Subperm degs →
      (∀ K ∈ kids, EdgeOk d s K.d K.s) → (∀ K ∈ kids, Wf n t K) → Wf n t (RT.mk d s degs kids)

theorem Wf.kids {n t : ℕ} {T : RT} (h : Wf n t T) : ∀ K ∈ T.kids, Wf n t K := by
  cases h with | mk _ _ _ _ _ _ _ hk => exact hk

theorem Wf.edge {n t : ℕ} {T : RT} (h : Wf n t T) : ∀ K ∈ T.kids, EdgeOk T.d T.s K.d K.s := by
  cases h with | mk _ _ _ _ _ _ he _ => exact he

theorem Wf.s_pos {n t : ℕ} {T : RT} (h : Wf n t T) : 0 < T.s := by
  cases h with | mk hs => exact hs

theorem Wf.s_le {n t : ℕ} {T : RT} (h : Wf n t T) : T.s ≤ n := by
  cases h with | mk _ hs => exact hs

theorem Wf.degs_ne {n t : ℕ} {T : RT} (h : Wf n t T) : T.degs ≠ [] := by
  cases h with | mk _ _ hs => exact hs

theorem Wf.degs_gt {n t : ℕ} {T : RT} (h : Wf n t T) : ∀ x ∈ T.degs, t < x := by
  cases h with | mk _ _ _ hs => exact hs

theorem Wf.d_dvd {n t : ℕ} {T : RT} (h : Wf n t T) : T.d ∣ lcmList T.degs := by
  cases h with | mk _ _ _ _ hs => exact hs

theorem Wf.sub {n t : ℕ} {T : RT} (h : Wf n t T) : (T.kids.map RT.degs).flatten.Subperm T.degs := by
  cases h with | mk _ _ _ _ _ hs => exact hs

/-! ## Levels -/

/-- The nodes `k` generations below a list of nodes. -/
def levelAt : ℕ → List RT → List RT
  | 0, F => F
  | k + 1, F => levelAt k (F.flatMap RT.kids)

theorem levelAt_flatMap (k : ℕ) : ∀ F : List RT, levelAt k F = F.flatMap (fun T => levelAt k [T]) := by
  induction k with
  | zero => intro F; simp [levelAt]
  | succ k ih =>
    intro F
    simp only [levelAt]
    rw [ih, List.flatMap_assoc]
    simp only [levelAt, List.flatMap_singleton]
    congr 1; funext x; exact (ih _).symm

/-- Sum of the degrees stored in a list of nodes. -/
def degSum (F : List RT) : ℕ := (F.map fun T => T.degs.sum).sum

theorem sum_kids_le {n t : ℕ} {T : RT} (h : Wf n t T) : degSum T.kids ≤ T.degs.sum := by
  have hs := h.sub
  obtain ⟨l, hperm, hsub⟩ := hs
  have h1 : (T.kids.map RT.degs).flatten.sum = l.sum := hperm.sum_eq.symm
  have h2 : l.sum ≤ T.degs.sum := hsub.sum_le_sum (fun _ _ => Nat.zero_le _)
  have h3 : degSum T.kids = (T.kids.map RT.degs).flatten.sum := by
    unfold degSum
    rw [List.sum_flatten, List.map_map]; rfl
  omega

theorem levelAt_wf {n t : ℕ} (k : ℕ) : ∀ F : List RT, (∀ T ∈ F, Wf n t T) →
    (∀ T ∈ levelAt k F, Wf n t T) ∧ degSum (levelAt k F) ≤ degSum F := by
  induction k with
  | zero => intro F hF; exact ⟨hF, le_rfl⟩
  | succ k ih =>
    intro F hF
    have hk : ∀ T ∈ F.flatMap RT.kids, Wf n t T := by
      intro T hT
      obtain ⟨U, hU, hTU⟩ := List.mem_flatMap.1 hT
      exact (hF U hU).kids T hTU
    have hle : degSum (F.flatMap RT.kids) ≤ degSum F := by
      induction F with
      | nil => simp [degSum]
      | cons U F ih2 =>
        have hU := hF U (by simp)
        have hF' : ∀ T ∈ F, Wf n t T := fun T hT => hF T (by simp [hT])
        have hk' : ∀ T ∈ F.flatMap RT.kids, Wf n t T := by
          intro T hT
          obtain ⟨V, hV, hTV⟩ := List.mem_flatMap.1 hT
          exact (hF' V hV).kids T hTV
        have := ih2 hF' hk' 
        simp only [degSum, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons] at this ⊢
        have h5 := sum_kids_le hU
        simp only [degSum] at h5
        omega
    obtain ⟨a, b⟩ := ih _ hk
    exact ⟨a, b.trans hle⟩

/-- The levels of the tree `T`, as lists of degree lists, for the first `D` generations. -/
def levels (T : RT) (D : ℕ) : List (List (List ℕ)) :=
  (List.range D).map fun k => (levelAt k [T]).map RT.degs

theorem levels_length (T : RT) (D : ℕ) : (levels T D).length = D := by simp [levels]

theorem levels_valid {n t : ℕ} {T : RT} (hT : Wf n t T) (hroot : T.degs.sum ≤ n) (D : ℕ) :
    ∀ lv ∈ levels T D, ValidLevel n t lv := by
  intro lv hlv
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hlv
  obtain ⟨hw, hs⟩ := levelAt_wf (n := n) (t := t) k [T] (by simpa using hT)
  refine ⟨?_, ?_⟩
  · intro node hn
    obtain ⟨U, hU, rfl⟩ := List.mem_map.1 hn
    exact ⟨(hw U hU).degs_ne, (hw U hU).degs_gt⟩
  · rw [List.sum_flatten, List.map_map]
    have : degSum (levelAt k [T]) = ((levelAt k [T]).map (List.sum ∘ RT.degs)).sum := by
      simp [degSum, Function.comp_def]
    rw [← this]
    refine hs.trans ?_
    simpa [degSum] using hroot

/-! ## Depth -/

theorem lcmList_ne_zero : ∀ ds : List ℕ, (∀ x ∈ ds, 0 < x) → lcmList ds ≠ 0
  | [], _ => by simp [lcmList]
  | b :: l, h => by
    simp only [lcmList]
    exact Nat.lcm_ne_zero (h b (by simp)).ne' (lcmList_ne_zero l fun x hx => h x (by simp [hx]))

theorem fact_lcmList_le {n : ℕ} {ds : List ℕ} (h : ∀ x ∈ ds, 0 < x ∧ x ≤ n) (p : ℕ) :
    (lcmList ds).factorization p ≤ Nat.log 2 n := by
  induction ds with
  | nil => simp [lcmList]
  | cons a ds ih =>
    have ha := h a (by simp)
    have hds : ∀ x ∈ ds, 0 < x ∧ x ≤ n := fun x hx => h x (by simp [hx])
    have hl : lcmList ds ≠ 0 := lcmList_ne_zero ds fun x hx => (hds x hx).1
    simp only [lcmList]
    rw [Nat.factorization_lcm ha.1.ne' hl]
    simp only [Finsupp.sup_apply]
    refine sup_le ?_ (ih hds)
    by_cases hp : p.Prime
    · have h1 : p ^ (a.factorization p) ∣ a := Nat.ordProj_dvd a p
      have h2 : p ^ (a.factorization p) ≤ n := (Nat.le_of_dvd ha.1 h1).trans ha.2
      have h3 : 2 ^ (a.factorization p) ≤ n :=
        (Nat.pow_le_pow_left hp.two_le _).trans h2
      exact Nat.le_log_of_pow_le (by norm_num) h3
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem level_empty {n t : ℕ} (k : ℕ) : ∀ (E : ℕ) (T : RT), Wf n t T →
    (∀ p, T.d.factorization p ≤ E) → E + Nat.log 2 (n / T.s) < k → levelAt k [T] = [] := by
  induction k with
  | zero => intro E T _ _ h; omega
  | succ k ih =>
    intro E T hT hE hk
    have hfl : levelAt (k + 1) [T] = T.kids.flatMap (fun K => levelAt k [K]) := by
      simp only [levelAt, List.flatMap_singleton]
      exact levelAt_flatMap k _
    rw [hfl]
    refine List.flatMap_eq_nil_iff.2 ?_
    intro K hK
    have hKw := hT.kids K hK
    obtain ⟨h1d, hdvd, hcase⟩ := hT.edge K hK
    have hdpos : T.d ≠ 0 := by omega
    have hKd : K.d ≠ 0 := by
      intro h0; rw [h0] at hdvd; exact hdpos (Nat.eq_zero_of_zero_dvd hdvd)
    rcases hcase with ⟨hs, hdrop⟩ | hdouble
    · have hE1 : 1 ≤ E := by
        by_contra hE0
        have : E = 0 := by omega
        subst this
        apply absurd h1d
        have : T.d = 1 := by
          apply Nat.eq_of_factorization_eq hdpos one_ne_zero
          intro p; have := hE p; simp; omega
        omega
      refine ih (E - 1) K hKw ?_ (by rw [hs]; omega)
      intro p
      by_cases hp : p ∈ T.d.primeFactors
      · have := hdrop p hp
        have := hE p
        omega
      · have h0 : T.d.factorization p = 0 := by
          by_contra hne
          apply hp
          rw [← Nat.support_factorization]
          exact Finsupp.mem_support_iff.2 hne
        have : K.d.factorization p ≤ T.d.factorization p :=
          (Nat.factorization_le_iff_dvd hKd hdpos).2 hdvd p
        omega
    · have hsK := hKw.s_le
      have hspos := hT.s_pos
      have hq1 : n / K.s ≤ n / T.s / 2 := by
        rw [Nat.div_div_eq_div_mul]
        exact Nat.div_le_div_left (by omega) (by omega)
      have hq2 : 2 ≤ n / T.s := by
        rw [Nat.le_div_iff_mul_le hspos]; omega
      have hlog : Nat.log 2 (n / K.s) + 1 ≤ Nat.log 2 (n / T.s) := by
        have h1 := Nat.log_mono_right (b := 2) hq1
        have h2 := Nat.log_div_base 2 (n / T.s)
        have h3 : 1 ≤ Nat.log 2 (n / T.s) := Nat.le_log_of_pow_le (by norm_num) (by simpa using hq2)
        omega
      refine ih E K hKw ?_ (by omega)
      intro p
      have : K.d.factorization p ≤ T.d.factorization p :=
        (Nat.factorization_le_iff_dvd hKd hdpos).2 hdvd p
      have := hE p
      omega

theorem levelAt_succ_nil (k : ℕ) : ∀ F : List RT, levelAt k F = [] → levelAt (k + 1) F = [] := by
  induction k with
  | zero => intro F h; simp [levelAt] at h ⊢; simp [h]
  | succ k ih => intro F h; exact ih _ h

/-- **Depth of the recursion ([1, Lemma 7], for the model above).** If the irreducible degrees
at the root are at most `n`, there are no nodes at depth `2 * log2 n + 1`; the depth is at most `2 * log2 n`. -/
theorem depth_le {n t : ℕ} {T : RT} (hT : Wf n t T) (hroot : T.degs.sum ≤ n) :
    levelAt (2 * Nat.log 2 n + 1) [T] = [] := by
  have hdeg : ∀ x ∈ T.degs, 0 < x ∧ x ≤ n := by
    intro x hx
    have h1 : x ≤ T.degs.sum := List.le_sum_of_mem hx
    have h2 := hT.degs_gt x hx
    omega
  refine level_empty _ (Nat.log 2 n) T hT ?_ ?_
  · intro p
    have hl : lcmList T.degs ≠ 0 := lcmList_ne_zero _ fun x hx => (hdeg x hx).1
    have hd0 : T.d ≠ 0 := by
      intro h0; have := hT.d_dvd; rw [h0] at this; exact hl (Nat.eq_zero_of_zero_dvd this)
    exact ((Nat.factorization_le_iff_dvd hd0 hl).2 hT.d_dvd p).trans (fact_lcmList_le hdeg p)
  · have : Nat.log 2 (n / T.s) ≤ Nat.log 2 n :=
      Nat.log_mono_right (Nat.div_le_self _ _)
    omega

/-- The levels beyond the depth bound are empty, so the first `2 * log2 n + 1` levels contain every node. -/
theorem levels_cover {n t : ℕ} {T : RT} (hT : Wf n t T) (hroot : T.degs.sum ≤ n) :
    ∀ k, 2 * Nat.log 2 n + 1 ≤ k → levelAt k [T] = [] := by
  intro k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h := depth_le hT hroot
  clear hk
  induction j with
  | zero => simpa using h
  | succ j ih =>
    exact levelAt_succ_nil _ _ ih

end U05T1
