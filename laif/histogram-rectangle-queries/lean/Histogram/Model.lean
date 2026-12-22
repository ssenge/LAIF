import Mathlib
import Histogram.Basic

/-!
# The largest rectangle: definitions

Heights are `h : ℤ → ℝ`, the histogram has the positions `0, …, n - 1`. The rectangle on `[l, r]` has the height of
its lowest bar. `OPT h n` is the largest area. `Lrun h n t` is the length of the longest run of positions in
`[0, n)` with all heights at least `t`.
-/

namespace Histogram

open Finset

open scoped Classical

/-- The lowest height on `[l, r]` (zero for the empty interval). -/
noncomputable def minH (h : ℤ → ℝ) (l r : ℤ) : ℝ :=
  if hlr : l ≤ r then (Finset.Icc l r).inf' (Finset.nonempty_Icc.2 hlr) h else 0

/-- The area of the rectangle on `[l, r]`: its length times its lowest height. -/
noncomputable def area (h : ℤ → ℝ) (l r : ℤ) : ℝ := ((r - l + 1 : ℤ) : ℝ) * minH h l r

/-- `[l, r]` is a nonempty interval inside the positions `0, …, n - 1`. -/
def Valid (n : ℕ) (l r : ℤ) : Prop := 0 ≤ l ∧ l ≤ r ∧ r < n

/-- The largest area of a rectangle under the histogram. -/
noncomputable def OPT (h : ℤ → ℝ) (n : ℕ) : ℝ := sSup {a | ∃ l r, Valid n l r ∧ a = area h l r}

/-- Length of the longest run of positions in `[0, n)` all of whose heights are at least `t`. -/
noncomputable def Lrun (h : ℤ → ℝ) (n : ℕ) (t : ℝ) : ℕ :=
  (((Finset.Ico (0 : ℤ) n) ×ˢ (Finset.Ico (0 : ℤ) n)).filter
    (fun x => x.1 ≤ x.2 ∧ ∀ i, x.1 ≤ i → i ≤ x.2 → t ≤ h i)).sup (fun x => (x.2 - x.1 + 1).toNat)

theorem le_minH {h : ℤ → ℝ} {l r : ℤ} {v : ℝ} (hlr : l ≤ r) :
    v ≤ minH h l r ↔ ∀ i, l ≤ i → i ≤ r → v ≤ h i := by
  unfold minH
  rw [dif_pos hlr, Finset.le_inf'_iff]
  simp [and_imp]

theorem minH_le {h : ℤ → ℝ} {l r i : ℤ} (hl : l ≤ i) (hr : i ≤ r) : minH h l r ≤ h i :=
  (le_minH (hl.trans hr)).1 le_rfl i hl hr

theorem exists_minH {h : ℤ → ℝ} {l r : ℤ} (hlr : l ≤ r) : ∃ i, l ≤ i ∧ i ≤ r ∧ minH h l r = h i := by
  unfold minH
  rw [dif_pos hlr]
  obtain ⟨i, hi, e⟩ := Finset.exists_mem_eq_inf' (Finset.nonempty_Icc.2 hlr) h
  simp only [Finset.mem_Icc] at hi
  exact ⟨i, hi.1, hi.2, e⟩

theorem areaSet_finite (h : ℤ → ℝ) (n : ℕ) : {a | ∃ l r, Valid n l r ∧ a = area h l r}.Finite := by
  refine Set.Finite.subset (((Finset.Icc (0 : ℤ) n) ×ˢ (Finset.Icc (0 : ℤ) n)).finite_toSet.image
    (fun x => area h x.1 x.2)) ?_
  rintro a ⟨l, r, ⟨h0, h1, h2⟩, rfl⟩
  exact ⟨(l, r), by simp; omega, rfl⟩

theorem area_le_OPT {h : ℤ → ℝ} {n : ℕ} {l r : ℤ} (hv : Valid n l r) : area h l r ≤ OPT h n :=
  le_csSup (areaSet_finite h n).bddAbove ⟨l, r, hv, rfl⟩

theorem OPT_attained (h : ℤ → ℝ) {n : ℕ} (hn : 1 ≤ n) : ∃ l r, Valid n l r ∧ OPT h n = area h l r := by
  have hne : {a | ∃ l r, Valid n l r ∧ a = area h l r}.Nonempty :=
    ⟨area h 0 0, 0, 0, ⟨le_rfl, le_rfl, by exact_mod_cast hn⟩, rfl⟩
  obtain ⟨l, r, hv, e⟩ := hne.csSup_mem (areaSet_finite h n)
  exact ⟨l, r, hv, e⟩

theorem area_nonneg {h : ℤ → ℝ} {n : ℕ} (hnn : ∀ i : ℤ, 0 ≤ i → i < n → 0 ≤ h i) {l r : ℤ} (hv : Valid n l r) :
    0 ≤ area h l r := by
  obtain ⟨h0, h1, h2⟩ := hv
  unfold area
  have : 0 ≤ minH h l r := (le_minH h1).2 fun i hi hi' => hnn i (by omega) (by omega)
  have : (0 : ℝ) ≤ ((r - l + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ r - l + 1)
  positivity

theorem OPT_nonneg {h : ℤ → ℝ} {n : ℕ} (hn : 1 ≤ n) (hnn : ∀ i : ℤ, 0 ≤ i → i < n → 0 ≤ h i) : 0 ≤ OPT h n := by
  obtain ⟨l, r, hv, e⟩ := OPT_attained h hn
  rw [e]; exact area_nonneg hnn hv

theorem le_Lrun {h : ℤ → ℝ} {n : ℕ} {t : ℝ} {l r : ℤ} (hv : Valid n l r) (hall : ∀ i, l ≤ i → i ≤ r → t ≤ h i) :
    ((r - l + 1 : ℤ) : ℝ) ≤ Lrun h n t := by
  obtain ⟨h0, h1, h2⟩ := hv
  have : (r - l + 1).toNat ≤ Lrun h n t := by
    unfold Lrun
    exact Finset.le_sup (f := fun x : ℤ × ℤ => (x.2 - x.1 + 1).toNat) (b := (l, r))
      (Finset.mem_filter.2 ⟨by simp only [Finset.mem_product, Finset.mem_Ico]; omega, h1, hall⟩)
  have e : (((r - l + 1).toNat : ℕ) : ℝ) = ((r - l + 1 : ℤ) : ℝ) := by
    have : (((r - l + 1).toNat : ℕ) : ℤ) = r - l + 1 := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  rw [← e]; exact_mod_cast this

theorem Lrun_attained {h : ℤ → ℝ} {n : ℕ} {t : ℝ} (hpos : 0 < Lrun h n t) :
    ∃ l r, Valid n l r ∧ (∀ i, l ≤ i → i ≤ r → t ≤ h i) ∧ (r - l + 1).toNat = Lrun h n t := by
  unfold Lrun at hpos ⊢
  have hne : (((Finset.Ico (0 : ℤ) n) ×ˢ (Finset.Ico (0 : ℤ) n)).filter
      (fun x => x.1 ≤ x.2 ∧ ∀ i, x.1 ≤ i → i ≤ x.2 → t ≤ h i)).Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty] at hc
    rw [hc] at hpos; simp at hpos
  obtain ⟨x, hx, e⟩ := Finset.exists_mem_eq_sup _ hne (fun x : ℤ × ℤ => (x.2 - x.1 + 1).toNat)
  rw [Finset.mem_filter] at hx
  obtain ⟨hx1, hx2, hx3⟩ := hx
  simp only [Finset.mem_product, Finset.mem_Ico] at hx1
  exact ⟨x.1, x.2, ⟨hx1.1.1, hx2, hx1.2.2⟩, hx3, e.symm⟩

end Histogram
