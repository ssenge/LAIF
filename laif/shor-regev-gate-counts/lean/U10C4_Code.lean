import Mathlib

/-!
# Network codes with one bit per edge, and their rate

A network code on an undirected graph `G` for the pairs `(s j, t j)` uses every edge in at most
one direction, so that the used directions form an acyclic digraph (witnessed by a rank).  The
source `s j` receives the bit `A j`.  Each used arc `(u, v)` carries one bit, computed by an edge
function from the bits received by `u` and the source bit of `u`; the edge function may read
only the bits on arcs entering `u`.  The sink `t j` decodes `A j` from the bits entering it.

The source bits `A` are uniform on `J → Bool`.  The entropy of a random variable is the Shannon
entropy in bits.  The code has rate `1` for unit capacities when every source has entropy at
least `1` and the message on every used arc has entropy at most `1`.
-/

set_option linter.unusedSectionVars false

namespace U10C4

open Finset

variable {V J : Type} [Fintype J] [DecidableEq J]

/-- Shannon entropy in bits of a function of the uniformly distributed source bits. -/
noncomputable def entropy {α : Type} [Fintype α] [DecidableEq α] (X : (J → Bool) → α) : ℝ :=
  ∑ y : α, Real.negMulLog
    (((univ.filter fun A => X A = y).card : ℝ) / (2 ^ Fintype.card J : ℝ)) / Real.log 2

open Classical in
/-- The source bit entering the vertex `u`: `A j` if `u = s j`, and `false` if `u` is no source. -/
noncomputable def srcBit (s : J → V) (A : J → Bool) (u : V) : Bool :=
  if h : ∃ j, s j = u then A h.choose else false

lemma srcBit_eq (s : J → V) (hs : Function.Injective s) (A : J → Bool) (j : J) :
    srcBit s A (s j) = A j := by
  have h : ∃ j', s j' = s j := ⟨j, rfl⟩
  unfold srcBit
  rw [dif_pos h, hs h.choose_spec]

open Classical in
/-- A one-bit network code on `G` for the pairs `(s j, t j)`. -/
structure BitCode [DecidableEq V] [Fintype V] (G : SimpleGraph V) (s t : J → V) where
  /-- the arcs: the used direction of the used edges -/
  arc : V → V → Prop
  arc_adj : ∀ u v, arc u v → G.Adj u v
  rank : V → ℕ
  arc_rank : ∀ u v, arc u v → rank u < rank v
  /-- the edge function of the arc `(u, v)`: bits received at `u` and the source bit of `u` -/
  f : V → V → (V → Bool) → Bool → Bool
  f_local : ∀ u v (inm inm' : V → Bool) b, arc u v →
    (∀ w, arc w u → inm w = inm' w) → f u v inm b = f u v inm' b
  /-- the bit on the arc `(u, v)` for the source bits `A` -/
  msg : (J → Bool) → V → V → Bool
  msg_spec : ∀ A u v, arc u v →
    msg A u v = f u v (fun w => if arc w u then msg A w u else false) (srcBit s A u)
  /-- the decoder of the sink `t j` -/
  dec : J → (V → Bool) → Bool
  dec_local : ∀ j (inm inm' : V → Bool), (∀ w, arc w (t j) → inm w = inm' w) →
    dec j inm = dec j inm'
  dec_correct : ∀ A j, dec j (fun w => if arc w (t j) then msg A w (t j) else false) = A j

variable [Fintype V] [DecidableEq V]

/-- The code has rate `1` for unit capacities: every source bit has entropy at least `1` and the
bit on every arc has entropy at most `1`. -/
def BitCode.Rate1 {G : SimpleGraph V} {s t : J → V} (c : BitCode G s t) : Prop :=
  (∀ j, 1 ≤ entropy (fun A : J → Bool => A j)) ∧
    ∀ u v, c.arc u v → entropy (fun A => c.msg A u v) ≤ 1

lemma entropy_bool (X : (J → Bool) → Bool) :
    entropy X = Real.binEntropy (((univ.filter fun A => X A = true).card : ℝ) /
      (2 ^ Fintype.card J : ℝ)) / Real.log 2 := by
  have hN : ((2 : ℝ) ^ Fintype.card J) ≠ 0 := by positivity
  have hcard : (univ.filter fun A => X A = true).card + (univ.filter fun A => X A = false).card =
      2 ^ Fintype.card J := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (J → Bool)))
      (fun A => X A = true)
    simp only [Bool.not_eq_true] at h
    rw [h]; simp [Fintype.card_fun]
  have hq : (((univ.filter fun A => X A = false).card : ℝ) / (2 ^ Fintype.card J : ℝ)) =
      1 - ((univ.filter fun A => X A = true).card : ℝ) / (2 ^ Fintype.card J : ℝ) := by
    have : (((univ.filter fun A => X A = true).card : ℝ) +
        ((univ.filter fun A => X A = false).card : ℝ)) = (2 : ℝ) ^ Fintype.card J := by
      exact_mod_cast hcard
    field_simp
    linarith
  unfold entropy
  rw [← Finset.sum_div, Fintype.sum_bool, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, hq]

/-- Every bit has entropy at most one. -/
lemma entropy_bool_le_one (X : (J → Bool) → Bool) : entropy X ≤ 1 := by
  rw [entropy_bool]
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_one h2]
  exact Real.binEntropy_le_log_two

/-- A uniform source bit has entropy exactly one. -/
lemma entropy_source (j : J) : entropy (fun A : J → Bool => A j) = 1 := by
  rw [entropy_bool]
  have hcard : 2 * (univ.filter fun A : J → Bool => A j = true).card = 2 ^ Fintype.card J := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (J → Bool)))
      (fun A => A j = true)
    have hflip : (univ.filter fun A : J → Bool => A j = true).card =
        (univ.filter fun A : J → Bool => ¬ A j = true).card := by
      refine Finset.card_nbij' (fun A => Function.update A j false)
        (fun A => Function.update A j true) ?_ ?_ ?_ ?_
      · intro A _; simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]; simp
      · intro A _; simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]; simp
      · intro A hA
        simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hA
        funext i
        by_cases hi : i = j
        · subst hi; simp [hA]
        · simp [hi]
      · intro A hA
        simp only [Finset.mem_coe, mem_filter, mem_univ, true_and, Bool.not_eq_true] at hA
        funext i
        by_cases hi : i = j
        · subst hi; simp [hA]
        · simp [hi]
    have : (univ : Finset (J → Bool)).card = 2 ^ Fintype.card J := by simp [Fintype.card_fun]
    omega
  have hp : ((univ.filter fun A : J → Bool => A j = true).card : ℝ) / (2 ^ Fintype.card J : ℝ) =
      2⁻¹ := by
    have : (2 : ℝ) * ((univ.filter fun A : J → Bool => A j = true).card : ℝ) =
        (2 : ℝ) ^ Fintype.card J := by exact_mod_cast hcard
    field_simp
    linarith
  rw [hp, Real.binEntropy_two_inv]
  exact div_self (Real.log_pos (by norm_num)).ne'

/-- Every one-bit network code has rate one: the source bits are uniform, and every arc
carries a single bit. -/
theorem BitCode.rate1 {G : SimpleGraph V} {s t : J → V} (c : BitCode G s t) : c.Rate1 :=
  ⟨fun j => (entropy_source j).ge, fun u v _ => entropy_bool_le_one _⟩

end U10C4
