import Mathlib
import UnitriHSPMain
import Targets.QModel
import Units.T07_PrepB

/-!
# Prefix counts and rotation angles

For a finite set `S` of bit strings, `Ncnt S k x` counts the members agreeing with `x` on the
first `k` positions. The rotation angle at position `k` splits this count between the two values of
bit `k`.
-/

namespace Targets
open scoped Classical

variable {w : ℕ}

/-- Replace bit `k` of `x` by `c`. -/
def setb (x : Bits w) (k : ℕ) (c : Bool) : Bits w := fun j => if j.val = k then c else x j

/-- Number of members of `S` agreeing with `x` below position `k`. -/
def Ncnt (S : Finset (Bits w)) (k : ℕ) (x : Bits w) : ℕ :=
  (S.filter (fun y => ∀ j : Fin w, j.val < k → y j = x j)).card

theorem Ncnt_congr (S : Finset (Bits w)) (k : ℕ) {x x' : Bits w}
    (h : ∀ j : Fin w, j.val < k → x j = x' j) : Ncnt S k x = Ncnt S k x' := by
  unfold Ncnt
  congr 1
  apply Finset.filter_congr
  intro y _
  exact forall_congr' fun j => imp_congr_right fun hj => by rw [h j hj]

theorem Ncnt_zero (S : Finset (Bits w)) (x : Bits w) : Ncnt S 0 x = S.card := by
  simp [Ncnt]

theorem Ncnt_full (S : Finset (Bits w)) (x : Bits w) : Ncnt S w x = if x ∈ S then 1 else 0 := by
  unfold Ncnt
  have : S.filter (fun y => ∀ j : Fin w, j.val < w → y j = x j) = if x ∈ S then {x} else ∅ := by
    ext y
    split_ifs with hx
    · simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h⟩; funext j; exact h j j.2
      · rintro rfl; exact ⟨hx, fun j _ => rfl⟩
    · simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hy, h⟩
      apply hx
      have : y = x := funext fun j => h j j.2
      rwa [this] at hy
  rw [this]
  split_ifs <;> simp

theorem setb_self {x : Bits w} {k : ℕ} (hk : k < w) {c : Bool} (h : x ⟨k, hk⟩ = c) :
    setb x k c = x := by
  funext j
  by_cases hj : j.val = k
  · have : j = ⟨k, hk⟩ := Fin.ext hj
    subst this; simp [setb, h]
  · simp [setb, hj]

theorem Ncnt_split (S : Finset (Bits w)) {k : ℕ} (hk : k < w) (x : Bits w) :
    Ncnt S (k + 1) (setb x k false) + Ncnt S (k + 1) (setb x k true) = Ncnt S k x := by
  have key : ∀ c : Bool, Ncnt S (k + 1) (setb x k c) =
      ((S.filter (fun y => ∀ j : Fin w, j.val < k → y j = x j)).filter
        (fun y => y ⟨k, hk⟩ = c)).card := by
    intro c
    unfold Ncnt
    rw [Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro y _
    constructor
    · intro h
      refine ⟨fun j hj => ?_, ?_⟩
      · have := h j (by omega)
        simpa [setb, show j.val ≠ k by omega] using this
      · have := h ⟨k, hk⟩ (by simp)
        simpa [setb] using this
    · rintro ⟨h1, h2⟩ j hj
      by_cases hjk : j.val = k
      · have : j = ⟨k, hk⟩ := Fin.ext hjk
        subst this
        simpa [setb] using h2
      · simp only [setb, hjk, ite_false]
        exact h1 j (by omega)
  rw [key, key]
  have := Finset.card_filter_add_card_filter_not (s := S.filter (fun y => ∀ j : Fin w, j.val < k → y j = x j))
    (fun y : Bits w => y ⟨k, hk⟩ = true)
  have e : (S.filter (fun y => ∀ j : Fin w, j.val < k → y j = x j)).filter
      (fun y => y ⟨k, hk⟩ = false) = (S.filter (fun y => ∀ j : Fin w, j.val < k → y j = x j)).filter
      (fun y => ¬ y ⟨k, hk⟩ = true) := Finset.filter_congr (by intro y _; simp)
  rw [e, add_comm]
  exact this

theorem Ncnt_le (S : Finset (Bits w)) {k : ℕ} (hk : k < w) (x : Bits w) :
    Ncnt S (k + 1) (setb x k true) ≤ Ncnt S k x := by
  have := Ncnt_split S hk x
  omega

/-- The rotation angle at position `k` along the prefix `x`. -/
noncomputable def thf (S : Finset (Bits w)) (k : ℕ) (x : Bits w) : ℝ :=
  -Real.arcsin (Real.sqrt ((Ncnt S (k + 1) (setb x k true) : ℝ) / (Ncnt S k x : ℝ)))

theorem thf_congr (S : Finset (Bits w)) (k : ℕ) {x x' : Bits w}
    (h : ∀ j : Fin w, j.val < k → x j = x' j) : thf S k x = thf S k x' := by
  unfold thf
  rw [Ncnt_congr S k h, Ncnt_congr S (k + 1) (x := setb x k true) (x' := setb x' k true)]
  intro j hj
  by_cases hjk : j.val = k
  · simp [setb, hjk]
  · simp only [setb, hjk, ite_false]
    exact h j (by omega)

end Targets
