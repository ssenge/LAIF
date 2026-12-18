import Mathlib
import U11C4_Iter
/-! Pointwise iteration lemma and counted error budget.

* `iter_floor_budget`  abstract iteration with a second index `e` (accumulated error) and a family
  of indices `ι`: each round at a radius `r ≥ q` multiplies the radius by `ct` and adds `ε0` to the
  error.  After `l` rounds, with `l - 1` the least power with `ct^(l-1) * r1 ≤ q`, the statement
  holds at radius `ct * q` with error `(l + 2) ε0`.
* `budget_le`          `(l + 2) ε0 ≤ ε1` for `ε0 = ε1 / (4 l)` and `1 ≤ l`.
* `iterCore_pointwise` `IterCore` from a per-index family of one-round statements. -/
open Real MlweC MlweE MlweH

namespace U11M4

/-- Counted abstract iteration over a family of indices.  If every round at radius `r ≥ q` turns
`Good i r e` into `Good i (ct * r) (e + ε0)`, `Good` is monotone in the radius and holds at a radius
`r0` with error `2 ε0` for every index, then there is a round count `l ≥ 1` (determined by `ct`, `q`
and `max r0 q` alone: `l - 1` is the least power with `ct^(l-1) * max r0 q ≤ q`) such that
`Good i (ct * q) ((l + 2) ε0)` for every index. -/
theorem iter_floor_budget {ι : Type} {Good : ι → ℝ → ℝ → Prop} {ct q r0 ε0 : ℝ}
    (hct0 : 0 < ct) (hct : ct ≤ 1 / sqrt 2) (hq : 0 < q) (hr0 : 0 < r0)
    (hmono : ∀ i r r' e, 0 < r → r ≤ r' → Good i r e → Good i r' e)
    (hG : ∀ i r e, q ≤ r → Good i r e → Good i (ct * r) (e + ε0))
    (h0 : ∀ i, Good i r0 (2 * ε0)) :
    ∃ l : ℕ, 1 ≤ l ∧ ct ^ (l - 1) * max r0 q ≤ q ∧
      (∀ j : ℕ, j < l - 1 → q < ct ^ j * max r0 q) ∧
      ∀ i, Good i (ct * q) ((l + 2) * ε0) := by
  have hct1 : ct < 1 := by
    have : 1 / sqrt 2 < 1 := by
      rw [div_lt_one (by positivity)]
      rw [show (1 : ℝ) = sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  set r1 := max r0 q with hr1
  have hr1pos : 0 < r1 := lt_max_of_lt_left hr0
  have hG1 : ∀ i, Good i r1 (2 * ε0) := fun i => hmono i r0 r1 _ hr0 (le_max_left _ _) (h0 i)
  have hex : ∃ I : ℕ, ct ^ I * r1 ≤ q := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hct0.le hct1
    have := (ht.mul_const r1).eventually (ge_mem_nhds (show (0 : ℝ) * r1 < q by simpa using hq))
    obtain ⟨I, hI⟩ := this.exists
    exact ⟨I, hI⟩
  classical
  set I := Nat.find hex with hI
  have hIle : ct ^ I * r1 ≤ q := Nat.find_spec hex
  have hgood : ∀ k : ℕ, k ≤ I → ∀ i, Good i (ct ^ k * r1) ((k + 2) * ε0) := by
    intro k
    induction k with
    | zero => intro _ i; simpa using hG1 i
    | succ k ih =>
      intro hk i
      have hlt : k < I := hk
      have hnot : ¬ ct ^ k * r1 ≤ q := Nat.find_min hex hlt
      push_neg at hnot
      have := hG i (ct ^ k * r1) _ hnot.le (ih hlt.le i)
      rw [pow_succ]
      convert this using 1
      · ring
      · push_cast; ring
  refine ⟨I + 1, by omega, by simpa using hIle, ?_, ?_⟩
  · intro j hj
    have : j < I := by simpa using hj
    exact not_le.1 (Nat.find_min hex this)
  · intro i
    have hGI := hgood I le_rfl i
    have hpos : 0 < ct ^ I * r1 := by positivity
    have hq1 := hmono i _ _ _ hpos hIle hGI
    have := hG i q _ le_rfl hq1
    convert this using 1
    push_cast; ring

/-- The error budget: `(l + 2) ε0 ≤ ε1` when `1 ≤ l` and `ε0 = ε1 / (4 l)`, `0 ≤ ε1`. -/
theorem budget_le {l : ℕ} {ε0 ε1 : ℝ} (hl : 1 ≤ l) (h1 : 0 ≤ ε1) (h : ε0 = ε1 / (4 * l)) :
    ((l : ℝ) + 2) * ε0 ≤ ε1 := by
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hpos : (0 : ℝ) < 4 * l := by linarith
  rw [h, mul_div_assoc', div_le_iff₀ hpos]
  nlinarith

/-- Pointwise iteration lemma: if for every index `i` (a lattice together with a solver) the
statement `Good c P i r` is monotone in the radius, holds at some radius, propagates through each
round at radius `r ≥ q`, and `Good` at every index at radius `F` gives `Red c P F`, then
`IterCore Red C1 Ce` holds. -/
theorem iterCore_pointwise {ι : ℕ → Par → Type} {Red : ℕ → Par → ℝ → Prop}
    {Good : ∀ c P, ι c P → ℝ → Prop} {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce)
    (hmono : ∀ c P i r r', Cond c P → 0 < r → r ≤ r' → Good c P i r → Good c P i r')
    (hinit : ∀ c P i, Cond c P → ∃ r0, 0 < r0 ∧ Good c P i r0)
    (hstep : ∀ c P i r, Cond c P → (P.q : ℝ) ≤ r →
      1 / sw C1 (kappa Ce P) P (r / P.q) ≤ r / sqrt 2 →
      Good c P i r → Good c P i (1 / sw C1 (kappa Ce P) P (r / P.q)))
    (hlink : ∀ c P F, Cond c P → (∀ i, Good c P i F) → Red c P F) :
    IterCore Red C1 Ce := by
  intro c P hc hR
  have hb := hc.2.2
  have hα : 0 < P.α := hb.2.2.2.2.2.2.1
  have hq2 : 2 ≤ P.q := hb.2.2.2.1
  have hn2 : (2 : ℝ) ≤ P.n := by exact_mod_cast hb.2.2.2.2.1
  have hq : (0 : ℝ) < P.q := by positivity
  have hn : (0 : ℝ) < P.n := by linarith
  have hκ : 0 < kappa Ce P := kappa_pos hb hCe
  set κ := kappa Ce P with hκdef
  set ct := MlweB.contr C1 (P.n : ℝ) κ P.α (P.q : ℝ) with hct
  have hctpos : 0 < ct := by rw [hct]; unfold MlweB.contr; positivity
  have hcle : ct ≤ 1 / sqrt 2 := by
    have := hR 1 one_pos
    rw [MlweG.inv_sw_eq_contr hα hq2] at this
    simpa using this
  have hfin : ∀ i, Good c P i (ct * P.q) := by
    intro i
    obtain ⟨r0, hr0, h0⟩ := hinit c P i hc
    have hmi : ∀ r r' : ℝ, 0 < r → r ≤ r' → Good c P i r → Good c P i r' :=
      fun r r' hr hrr h => hmono c P i r r' hc hr hrr h
    have hG : ∀ r, (P.q : ℝ) ≤ r → Good c P i r → Good c P i (ct * r) := by
      intro r hqr hO
      have hr0 : 0 < r := lt_of_lt_of_le hq hqr
      have e := MlweG.inv_sw_eq_contr (C1 := C1) (κ := κ) hα hq2 r
      have hOK := hR r hr0
      rw [e] at hOK
      have := hstep c P i r hc hqr (by rw [e]; exact hOK) hO
      rwa [e] at this
    exact U11C4.iter_floor (Good := Good c P i) hctpos hcle hq hr0 hmi hG h0
  have h1 : 1 / sw C1 κ P 1 = ct * P.q := by
    have := MlweG.inv_sw_eq_contr (C1 := C1) (κ := κ) hα hq2 (P.q : ℝ)
    rwa [div_self hq.ne'] at this
  rw [h1]
  have hsq1 : (1 : ℝ) ≤ sqrt (2 * P.n) := by
    rw [show (1 : ℝ) = sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have hpos : 0 < ct * P.q := by positivity
  exact hlink c P _ hc (fun i =>
    hmono c P i _ _ hc hpos (by nlinarith) (hfin i))

end U11M4
