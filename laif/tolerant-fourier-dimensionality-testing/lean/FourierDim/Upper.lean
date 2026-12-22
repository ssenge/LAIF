import FourierDim.Facts
import FourierDim.Prob

/-!
# Theorem 1: tolerant Fourier dimensionality testing with the square-root saving
-/

namespace FourierDim

open scoped ENNReal
open QueryModel QueryModel.Prog

variable {n : ℕ} {f : V n → ℝ} {ans : (q : Qry n) → PMF (Ans n q)}

/-! ## Amplitude estimation -/

/-- A run of amplitude estimation misses an interval containing the guaranteed interval with probability at
most `1/5`. -/
lemma est_bad (hAE : AESpec f ans) (S : List (V n)) (M : ℕ) (hM : 1 ≤ M) (bad : ℝ → Bool)
    (hbad : ∀ v : ℝ, |v - mass f (lspan S)| ≤
      2 * Real.pi * Real.sqrt (mass f (lspan S) * (1 - mass f (lspan S))) / M + Real.pi ^ 2 / M ^ 2 →
      bad v = false) :
    (ans (.est S M)).toOuterMeasure {r : ℝ | bad r = true} ≤ ENNReal.ofReal (1 / 5) := by
  refine le_trans (MeasureTheory.measure_mono ?_) ((hAE S M hM).trans (ENNReal.ofReal_le_ofReal ?_))
  · intro v hv h
    rw [Set.mem_setOf_eq, hbad v h] at hv
    exact Bool.false_ne_true hv
  · have h1 : Real.pi ^ 2 ≤ 10 := by
      have := Real.pi_lt_d2
      nlinarith [Real.pi_pos]
    have h2 : 4 / 5 ≤ 8 / Real.pi ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith

/-- The error of amplitude estimation when `M ≥ 60/s`. -/
lemma est_err (a s M : ℝ) (ha : 0 ≤ a) (hs : 0 < s) (hM : 60 / s ≤ M) :
    2 * Real.pi * Real.sqrt (a * (1 - a)) / M + Real.pi ^ 2 / M ^ 2
      ≤ 105 / 1000 * (Real.sqrt a * s) + 28 / 10000 * s ^ 2 := by
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have h1 : 1 / M ≤ s / 60 := by
    rw [div_le_div_iff₀ hM0 (by norm_num)]
    rw [div_le_iff₀ hs] at hM
    linarith
  have hπ := Real.pi_lt_d2
  have hπ0 := Real.pi_pos
  have h2 : Real.sqrt (a * (1 - a)) ≤ Real.sqrt a :=
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a])
  have h3 : 2 * Real.pi * Real.sqrt (a * (1 - a)) / M
      ≤ 2 * (315 / 100) * Real.sqrt a * (s / 60) := by
    rw [div_eq_mul_one_div]
    gcongr
    linarith
  have h4 : Real.pi ^ 2 / M ^ 2 ≤ 10 * (s / 60) ^ 2 := by
    rw [div_eq_mul_one_div, ← one_div_pow]
    refine mul_le_mul (by nlinarith) (pow_le_pow_left₀ (by positivity) h1 2) (by positivity)
      (by norm_num)
  have h5 : 0 ≤ Real.sqrt a * s := by positivity
  nlinarith [sq_nonneg s]

lemma four_fifths_pow (N : ℕ) (B : ℝ) (hB : 0 < B) (hN : 5 * Real.log B ≤ N) : (4 / 5 : ℝ) ^ N ≤ 1 / B := by
  have h : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5)) := by
    have := Real.one_sub_le_exp_neg (1 / 5); linarith
  calc (4 / 5 : ℝ) ^ N ≤ Real.exp (-(1 / 5)) ^ N := pow_le_pow_left₀ (by norm_num) h N
    _ = Real.exp (N * -(1 / 5)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-Real.log B) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / B := by rw [Real.exp_neg, Real.exp_log hB, one_div]

lemma three_quarters_pow (N : ℕ) (B : ℝ) (hB : 0 < B) (hN : 4 * Real.log B ≤ N) :
    (3 / 4 : ℝ) ^ N ≤ 1 / B := by
  have h : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4)) := by
    have := Real.one_sub_le_exp_neg (1 / 4); linarith
  calc (3 / 4 : ℝ) ^ N ≤ Real.exp (-(1 / 4)) ^ N := pow_le_pow_left₀ (by norm_num) h N
    _ = Real.exp (N * -(1 / 4)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-Real.log B) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / B := by rw [Real.exp_neg, Real.exp_log hB, one_div]

/-! ## Sampling -/

lemma cond_nonneg (W : Submodule (ZMod 2) (V n)) (s : V n) : 0 ≤ cond f W s := by
  unfold cond
  refine div_nonneg ?_ (mass_nonneg f W)
  split_ifs <;> positivity

lemma cond_of_mem {W : Submodule (ZMod 2) (V n)} {s : V n} (hs : s ∈ W) : cond f W s = 0 := by
  simp [cond, hs]

open Classical in
/-- The conditional probability of a string outside `T ⊇ W` is `μ(T̄)/μ(W̄)`. -/
lemma sum_cond_out {W T : Submodule (ZMod 2) (V n)} (hWT : W ≤ T) :
    ∑ s, (if s ∈ T then 0 else cond f W s) = mass f T / mass f W := by
  unfold mass cond
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : s ∈ T
  · simp [h]
  · have : s ∉ W := fun c => h (hWT c)
    simp [h, this, mass]

lemma sum_cond {W : Submodule (ZMod 2) (V n)} (hW : 0 < mass f W) : ∑ s, cond f W s = 1 := by
  unfold cond
  rw [← Finset.sum_div]
  exact div_self hW.ne'

lemma search_draws (hS : SearchSpec f ans) (S : List (V n)) (p : ℝ) (hp : 0 < p)
    (hpm : p ≤ mass f (lspan S)) :
    ∃ r, 1 / 2 ≤ r ∧ r ≤ 1 ∧ Draws ans S p r (cond f (lspan S)) := by
  obtain ⟨r, h1, h2, h3, h4⟩ := hS S p hp hpm
  exact ⟨r, h1, h2, h3, h4⟩

lemma lspan_cons (s : V n) (S : List (V n)) :
    lspan (s :: S) = Submodule.span (ZMod 2) {s} ⊔ lspan S := by
  unfold lspan
  rw [← Submodule.span_insert]
  congr 1
  ext x
  simp

lemma finrank_lspan_cons {s : V n} {S : List (V n)} (hs : s ∉ lspan S) :
    Module.finrank (ZMod 2) (lspan S) + 1 ≤ Module.finrank (ZMod 2) (lspan (s :: S)) := by
  refine Nat.succ_le_of_lt (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne ?_ ?_))
  · rw [lspan_cons]; exact le_sup_right
  · intro h
    apply hs
    rw [h, lspan_cons]
    exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self s)

/-! ## Phase A -/

/-- One round of phase A: the bad results have probability at most the decision error, plus the search
error, plus the bad samples, plus what the continuation contributes. -/
lemma phaseA_round (hAE : AESpec f ans) (hS : SearchSpec f ans) (k : ℕ) (L : ℝ) (hL : 0 < L) (fuel : ℕ)
    (S : List (V n)) (Bad : Set (Option (List (V n)))) (E : Set (Fin 1 → V n)) (d1 d2 : ℝ) (hd2 : 0 ≤ d2)
    (hstop : mass f (lspan S) < L → some S ∉ Bad) (d0 : ℝ) (hd0 : 0 ≤ d0)
    (hE : L / 2 ≤ mass f (lspan S) → iidPr (cond f (lspan S)) 1 E ≤ d0)
    (hcont : L / 2 ≤ mass f (lspan S) → ∀ g : Fin 1 → V n, g ∉ E →
      (out ans (if Module.finrank (ZMod 2) (lspan (g 0 :: S)) ≤ k then phaseA k L fuel (g 0 :: S)
        else .pure none)).toOuterMeasure Bad ≤ ENNReal.ofReal d2)
    (hd1 : (4 / 5 : ℝ) ^ tD k + ((3 / 4) ^ tS k * 2 + d0) ≤ d1) :
    (out ans (phaseA k L (fuel + 1) S)).toOuterMeasure Bad ≤ ENNReal.ofReal (d1 + d2) := by
  classical
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hM : 60 / Real.sqrt L ≤ (MA L : ℝ) := Nat.le_ceil _
  have hM1 : 1 ≤ MA L := Nat.one_le_iff_ne_zero.mpr
    (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (by positivity)))
  set a := mass f (lspan S) with ha
  have ha0 : 0 ≤ a := mass_nonneg _ _
  set large : ℝ → Bool := fun v => decide (3 * L / 4 ≤ v) with hlarge
  set bad : ℝ → Bool := fun v =>
    if L ≤ a then !large v else if a < L / 2 then large v else false with hbad
  have hgood : ∀ v : ℝ, |v - a| ≤ 2 * Real.pi * Real.sqrt (a * (1 - a)) / MA L
      + Real.pi ^ 2 / (MA L : ℝ) ^ 2 → bad v = false := by
    intro v hv
    have he := hv.trans (est_err a _ _ ha0 hsL hM)
    rw [Real.sq_sqrt hL.le] at he
    obtain ⟨h1, h2⟩ := abs_le.mp he
    have hsa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha0
    have hsL2 : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL.le
    simp only [hbad, hlarge]
    split_ifs with c1 c2
    · have : Real.sqrt L ≤ Real.sqrt a := Real.sqrt_le_sqrt c1
      have : Real.sqrt a * Real.sqrt L ≤ a := by
        calc Real.sqrt a * Real.sqrt L ≤ Real.sqrt a * Real.sqrt a :=
              mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)
          _ = a := hsa
      have : 3 * L / 4 ≤ v := by linarith
      simp [this]
    · have : Real.sqrt a * Real.sqrt L ≤ 71 / 100 * L := by
        have h3 : Real.sqrt a ≤ 71 / 100 * Real.sqrt L := by
          rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hL.le]
          linarith
        calc Real.sqrt a * Real.sqrt L ≤ 71 / 100 * Real.sqrt L * Real.sqrt L :=
              mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
          _ = 71 / 100 * L := by rw [mul_assoc, hsL2]
      have : ¬ 3 * L / 4 ≤ v := by
        intro h; linarith
      simp [this]
    · rfl
  have hdec := half_bad ans (.est S (MA L)) bad (tD k) (est_bad hAE S _ hM1 bad hgood)
  have hsplit : (4 / 5 : ℝ) ^ tD k + ((3 / 4) ^ tS k * 2 + d0 + d2) ≤ d1 + d2 := by linarith
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hsplit)
  rw [ENNReal.ofReal_add (by positivity) (by positivity), phaseA, out_bind]
  refine bind_le _ _ _ _ _ _ hdec fun l hl hnb => ?_
  have hlen : l.length = tD k := iid_length ans _ _ l hl
  have hnb' : ¬ tD k ≤ 2 * l.countP bad := hnb
  split_ifs with hdl
  · have haL : L / 2 ≤ a := by
      by_contra c
      push Not at c
      have : bad = large := by
        funext v
        simp only [hbad, if_neg (show ¬ L ≤ a by linarith), if_pos c]
      exact hnb' (this ▸ hdl)
    obtain ⟨r, hr, hr1, hd⟩ := search_draws hS S (L / 2) (by linarith) haL
    have hap : 0 < mass f (lspan S) := by rw [← ha]; linarith
    have hc := collect_bad ans S (L / 2) r (cond f (lspan S)) hd hr hr1 (cond_nonneg _)
      (sum_cond hap) (tS k) 1 E
    rw [out_bind, ENNReal.ofReal_add (by positivity) hd2]
    have hc' : (out ans (collect S (L / 2) (tS k) 1)).toOuterMeasure (badSet 1 E)
        ≤ ENNReal.ofReal ((3 / 4) ^ tS k * 2 + d0) := by
      refine hc.trans (ENNReal.ofReal_le_ofReal ?_)
      have := hE haL
      simp only [pow_one]
      linarith
    refine bind_le _ _ _ _ _ _ hc' fun o _ ho => ?_
    simp only [badSet, Set.mem_setOf_eq, not_forall] at ho
    obtain ⟨g, rfl, hg⟩ := ho
    have e : List.ofFn g = [g 0] := by simp [List.ofFn_succ]
    simp only [e]
    exact hcont haL g hg
  · rw [out_pure, PMF.toOuterMeasure_pure_apply, if_neg]
    · exact zero_le
    refine hstop ?_
    by_contra c
    push Not at c
    apply hnb'
    have : bad = fun v => !large v := by
      funext v
      simp only [hbad, if_pos c]
    rw [this]
    have h1 := List.length_eq_countP_add_countP large (l := l)
    have h2 : l.countP (fun v => !large v) = l.countP (fun v => decide ¬ large v = true) := by
      congr 1
    rw [h2]
    have h3 : ¬ tD k ≤ 2 * l.countP large := hdl
    omega

/-- The error of one round of phase A. -/
lemma round_err (k : ℕ) :
    (4 / 5 : ℝ) ^ tD k + (3 / 4) ^ tS k * 2 ≤ 1 / (100 * (k + 1)) := by
  have h1 := four_fifths_pow (tD k) (200 * (k + 1)) (by positivity) (Nat.le_ceil _)
  have h2 := three_quarters_pow (tS k) (400 * (k + 1)) (by positivity) (Nat.le_ceil _)
  have e : ∀ c : ℝ, (1 : ℝ) / (c * (k + 1)) = 1 / (k + 1) / c := fun c => by
    rw [div_div, mul_comm]
  rw [e] at h1 h2 ⊢
  linarith

/-- No case of phase A: it rejects, or ends with `dim W ≤ k` and `μ(W̄) < L`. -/
lemma phaseA_no (hAE : AESpec f ans) (hS : SearchSpec f ans) (k : ℕ) (L : ℝ) (hL : 0 < L) (fuel : ℕ)
    (S : List (V n)) (hdim : Module.finrank (ZMod 2) (lspan S) ≤ k) :
    (out ans (phaseA k L fuel S)).toOuterMeasure
      {r | ¬ (r = none ∨ ∃ S', r = some S' ∧ Module.finrank (ZMod 2) (lspan S') ≤ k ∧ mass f (lspan S') < L)}
      ≤ ENNReal.ofReal (fuel * (1 / (100 * (k + 1)))) := by
  classical
  induction fuel generalizing S with
  | zero =>
    rw [phaseA, out_pure, PMF.toOuterMeasure_pure_apply, if_neg (by simp)]
    exact zero_le
  | succ fuel ih =>
    have e : ((fuel + 1 : ℕ) : ℝ) * (1 / (100 * (k + 1)))
        = 1 / (100 * (k + 1)) + fuel * (1 / (100 * (k + 1))) := by push_cast; ring
    rw [e]
    refine phaseA_round hAE hS k L hL fuel S _ {g | g 0 ∈ lspan S} _ _ (by positivity)
      (fun h => ?_) 0 le_rfl (fun _ => ?_) (fun _ g _ => ?_) (by rw [add_zero]; exact round_err k)
    · simp only [Set.mem_setOf_eq, not_not]
      exact Or.inr ⟨S, rfl, hdim, h⟩
    · refine le_of_eq (Finset.sum_eq_zero fun g _ => ?_)
      rw [Set.indicator_apply]
      split_ifs with h
      · simp [cond_of_mem (f := f) (show g 0 ∈ lspan S from h)]
      · rfl
    · split_ifs with h
      · exact ih _ h
      · rw [out_pure, PMF.toOuterMeasure_pure_apply, if_neg (by simp)]
        exact zero_le

open Classical in
/-- Yes case of phase A: it ends with `W ≤ U` and `μ(W̄) < L`. -/
lemma phaseA_yes (hAE : AESpec f ans) (hS : SearchSpec f ans) (k : ℕ) (L ρ : ℝ) (hL : 0 < L) (hρ : 0 ≤ ρ)
    (U : Submodule (ZMod 2) (V n)) (hU : Module.finrank (ZMod 2) U ≤ k) (hUm : mass f U < L / 2)
    (hρU : mass f U / (L / 2) ≤ ρ) (fuel : ℕ)
    (S : List (V n)) (hSU : lspan S ≤ U) (hfuel : k + 1 ≤ fuel + Module.finrank (ZMod 2) (lspan S)) :
    (out ans (phaseA k L fuel S)).toOuterMeasure
      {r | ¬ ∃ S', r = some S' ∧ lspan S' ≤ U ∧ mass f (lspan S') < L}
      ≤ ENNReal.ofReal (fuel * (1 / (100 * (k + 1)))
          + (k - Module.finrank (ZMod 2) (lspan S) : ℕ) * ρ) := by
  induction fuel generalizing S with
  | zero =>
    have := (Submodule.finrank_mono hSU).trans hU
    omega
  | succ fuel ih =>
    set d := Module.finrank (ZMod 2) (lspan S) with hd
    have hdk : d ≤ k := (Submodule.finrank_mono hSU).trans hU
    set δ : ℝ := 1 / (100 * (k + 1)) with hδ
    have hδ0 : 0 ≤ δ := by positivity
    have hlt : L / 2 ≤ mass f (lspan S) → d < k := by
      intro h
      refine lt_of_le_of_ne hdk fun c => ?_
      have : lspan S = U := Submodule.eq_of_le_of_finrank_le hSU (by rw [← hd, c]; exact hU)
      rw [this] at h
      linarith
    by_cases hbig : L / 2 ≤ mass f (lspan S)
    swap
    · have h := phaseA_round hAE hS k L hL fuel S
        {r | ¬ ∃ S', r = some S' ∧ lspan S' ≤ U ∧ mass f (lspan S') < L} ∅ δ 0 le_rfl
        (fun h => by simpa using ⟨hSU, h⟩) 0 le_rfl (fun c => absurd c hbig) (fun c => absurd c hbig)
        (by rw [add_zero]; exact round_err k)
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : 0 ≤ (fuel : ℝ) * δ := by positivity
      have h2 : 0 ≤ ((k - d : ℕ) : ℝ) * ρ := by positivity
      push_cast [-Nat.cast_sub] at *
      nlinarith
    have hdk' := hlt hbig
    have hkd : (k - d : ℕ) = (k - (d + 1)) + 1 := by omega
    have e : ((fuel + 1 : ℕ) : ℝ) * δ + ((k - d : ℕ) : ℝ) * ρ
        = (δ + ρ) + (fuel * δ + ((k - (d + 1) : ℕ) : ℝ) * ρ) := by
      rw [hkd]; push_cast; ring
    rw [e]
    refine phaseA_round hAE hS k L hL fuel S _ {g | g 0 ∈ lspan S ∨ g 0 ∉ U} _ _ (by positivity)
      (fun h => by simpa using ⟨hSU, h⟩) ρ hρ (fun _ => ?_) (fun _ g hg => ?_) ?_
    · have h1 : iidPr (cond f (lspan S)) 1 {g | g 0 ∈ lspan S ∨ g 0 ∉ U}
          = ∑ s, (if s ∈ U then 0 else cond f (lspan S) s) := by
        unfold iidPr
        refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (V n)) _ _ fun g => ?_
        have e0 : (Equiv.funUnique (Fin 1) (V n)) g = g 0 := rfl
        rw [e0, Set.indicator_apply, Fin.prod_univ_one]
        by_cases h1 : g 0 ∈ lspan S
        · simp [h1, cond_of_mem (f := f) h1]
        · by_cases h2 : g 0 ∈ U <;> simp [h1, h2]
      rw [h1, sum_cond_out hSU]
      exact (div_le_div_of_nonneg_left (mass_nonneg _ _) (by linarith) hbig).trans hρU
    · simp only [Set.mem_setOf_eq, not_or, not_not] at hg
      have hsub : lspan (g 0 :: S) ≤ U := by
        rw [lspan_cons]
        exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hg.2) hSU
      have hdim := finrank_lspan_cons hg.1
      rw [if_pos ((Submodule.finrank_mono hsub).trans hU)]
      refine (ih _ hsub (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
      have : ((k - Module.finrank (ZMod 2) (lspan (g 0 :: S)) : ℕ) : ℝ) ≤ ((k - (d + 1) : ℕ) : ℝ) := by
        exact_mod_cast (show k - Module.finrank (ZMod 2) (lspan (g 0 :: S)) ≤ k - (d + 1) by omega)
      have := mul_le_mul_of_nonneg_right this hρ
      linarith
    · have := round_err k
      linarith

/-! ## Parameters -/

lemma Lam_ge (α : ℝ) (k : ℕ) : 4 ≤ Lam α k := le_max_left _ _

lemma Lam_ge' (α : ℝ) (k : ℕ) : 80 * α * k ≤ Lam α k := le_max_right _ _

/-- `ln(eΛ/x)`. -/
noncomputable def ell (α : ℝ) (k : ℕ) : ℝ := Real.log (Real.exp 1 * Lam α k / (1 - 2 * α))

lemma ell_eq (α : ℝ) (k : ℕ) (hα : α < 1 / 2) :
    ell α k = 1 + Real.log (Lam α k) - Real.log (1 - 2 * α) := by
  have hx : 0 < 1 - 2 * α := by linarith
  have hΛ : 0 < Lam α k := lt_of_lt_of_le (by norm_num) (Lam_ge α k)
  unfold ell
  rw [Real.log_div (by positivity) hx.ne', Real.log_mul (Real.exp_pos 1).ne' hΛ.ne', Real.log_exp]

lemma log_Lam_ge (α : ℝ) (k : ℕ) : 13 / 10 ≤ Real.log (Lam α k) := by
  have h4 : Real.log 4 ≤ Real.log (Lam α k) := Real.log_le_log (by norm_num) (Lam_ge α k)
  have : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_gt_d9
  linarith

lemma ell_ge (α : ℝ) (k : ℕ) (hα0 : 0 ≤ α) (hα : α < 1 / 2) : 23 / 10 ≤ ell α k := by
  have := log_Lam_ge α k
  have : Real.log (1 - 2 * α) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  rw [ell_eq α k hα]
  linarith

lemma mB_ge (α : ℝ) (k : ℕ) : 128 * Lam α k * k / (1 - 2 * α) ^ 2 * ell α k ≤ (mB k α : ℝ) :=
  Nat.le_ceil _

/-- `m ≥ 16k/x` and `m ≥ 100 k`. -/
lemma mB_big (α : ℝ) (k : ℕ) (hα0 : 0 ≤ α) (hα : α < 1 / 2) :
    100 * (k : ℝ) ≤ mB k α ∧ 16 * (k : ℝ) ≤ mB k α * (1 - 2 * α) := by
  have hx : 0 < 1 - 2 * α := by linarith
  have hx1 : 1 - 2 * α ≤ 1 := by linarith
  have hΛ := Lam_ge α k
  have hl := ell_ge α k hα0 hα
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : 1000 * (k : ℝ) / (1 - 2 * α) ^ 2 ≤ mB k α := by
    refine le_trans ?_ (mB_ge α k)
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h2 : 1000 ≤ 128 * Lam α k * ell α k := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h2 hk]
  rw [div_le_iff₀ (by positivity)] at h1
  have hm : (0 : ℝ) ≤ mB k α := Nat.cast_nonneg _
  have hx2 : (1 - 2 * α) ^ 2 ≤ 1 - 2 * α := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left hx2 hm
  have h4 : (mB k α : ℝ) * (1 - 2 * α) ≤ mB k α := by nlinarith
  constructor <;> nlinarith

/-- The union bound of the no case: `(em/k)^k exp(−x²(m − k)/(16Λ)) ≤ 1/20`. -/
lemma union_num (α : ℝ) (k : ℕ) (hk : 1 ≤ k) (hα0 : 0 ≤ α) (hα : α < 1 / 2) :
    (Real.exp 1 * mB k α / k) ^ k * Real.exp (-((1 - 2 * α) ^ 2 * ((mB k α : ℝ) - k) / (16 * Lam α k)))
      ≤ 1 / 20 := by
  set x := 1 - 2 * α with hxd
  have hx : 0 < x := by linarith
  have hx1 : x ≤ 1 := by linarith
  set Λ := Lam α k with hΛd
  have hΛ : 4 ≤ Λ := Lam_ge α k
  set l := ell α k with hld
  have hl : 23 / 10 ≤ l := ell_ge α k hα0 hα
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set m : ℝ := (mB k α : ℝ) with hmd
  have hm : 100 * (k : ℝ) ≤ m := (mB_big α k hα0 hα).1
  set y := m / k with hy
  set y0 := 128 * Λ / x ^ 2 * l with hy0
  set a := x ^ 2 / (16 * Λ) with had
  have hy0pos : 0 < y0 := by
    have : (0 : ℝ) < l := by linarith
    positivity
  have hyy : y0 ≤ y := by
    rw [hy, le_div_iff₀ (by linarith)]
    refine le_trans (le_of_eq ?_) (mB_ge α k)
    rw [hy0, hΛd, hld, hxd]; ring
  have hypos : 0 < y := lt_of_lt_of_le hy0pos hyy
  have hay0 : a * y0 = 8 * l := by
    rw [had, hy0]; field_simp; ring
  have ha0 : 0 < a := by positivity
  have ha : a ≤ 1 / 64 := by
    rw [had, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h1 : Real.log y - a * y ≤ Real.log y0 - a * y0 := by
    have h2 := Real.log_le_sub_one_of_pos (div_pos hypos hy0pos)
    rw [Real.log_div hypos.ne' hy0pos.ne'] at h2
    have h3 : y / y0 - 1 ≤ a * (y - y0) := by
      have h4 : y / y0 - 1 = (1 / y0) * (y - y0) := by field_simp
      rw [h4]
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      rw [div_le_iff₀ hy0pos, hay0]; linarith
    linarith
  have h5 : Real.log y0 ≤ 486 / 100 + 3 * l - 3 := by
    have hlpos : 0 < l := by linarith
    have e : Real.log y0 = Real.log 128 + Real.log Λ - 2 * Real.log x + Real.log l := by
      rw [hy0, Real.log_mul (by positivity) hlpos.ne', Real.log_div (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      norm_num
    have e128 : Real.log 128 = 7 * Real.log 2 := by
      rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    have h6 := Real.log_le_sub_one_of_pos hlpos
    have h7 : l = 1 + Real.log Λ - Real.log x := ell_eq α k hα
    have h8 : 0 ≤ Real.log Λ := Real.log_nonneg (by linarith)
    linarith
  have h9 : Real.log (Real.exp 1 * y) - a * (y - 1) ≤ -3 := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hypos.ne', Real.log_exp]
    linarith
  have e1 : Real.exp 1 * m / k = Real.exp 1 * y := by rw [hy]; ring
  have e2 : x ^ 2 * (m - k) / (16 * Λ) = k * (a * (y - 1)) := by
    have : (k : ℝ) ≠ 0 := by positivity
    rw [had, hy]; field_simp
  rw [e1, e2]
  have hey : 0 < Real.exp 1 * y := mul_pos (Real.exp_pos 1) hypos
  conv_lhs => rw [← Real.exp_log hey]
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  have h10 : (k : ℝ) * Real.log (Real.exp 1 * y) + -(k * (a * (y - 1))) ≤ -3 := by
    have := mul_le_mul_of_nonneg_left h9 (show (0 : ℝ) ≤ k by positivity)
    nlinarith
  refine (Real.exp_le_exp.mpr h10).trans ?_
  have h3 : (20 : ℝ) ≤ Real.exp 3 := by
    have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have := Real.exp_one_gt_d9
    rw [e]
    calc (20 : ℝ) ≤ 2.718 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h3

/-! ## Phase B -/

/-- Phase B: estimate `w = μ(W̄)`, then accept at once or search for `m` samples and look for `V`. -/
noncomputable def phaseB (k : ℕ) (α ε : ℝ) (S : List (V n)) : Prog (Qry n) (Ans n) Bool :=
  open Classical in
  (reps (.est S (MB α ε)) 25).bind fun l : List ℝ =>
    if med l ≤ (1 + 2 * α) * ε then .pure true
    else (collect S (7 * ε / 8) (4 * mB k α) (mB k α)).bind fun o =>
      match o with
      | none => .pure false
      | some l' => .pure (decide (Fits k S l' ((1 + 2 * α) * (ε / med l) * mB k α)))

lemma tester_eq (n k : ℕ) (α ε : ℝ) :
    tester n k α ε = (phaseA k (Lam α k * ε) (k + 1) []).bind fun r =>
      match r with
      | none => .pure false
      | some S => phaseB k α ε S := rfl

/-- The estimate of phase B is within `(x/8) max(w, ε)` except with probability `1/100`. -/
lemma estB (hAE : AESpec f ans) (S : List (V n)) (α ε : ℝ) (hα0 : 0 ≤ α) (hα : α < 1 / 2) (hε : 0 < ε) :
    (out ans (reps (.est S (MB α ε)) 25)).toOuterMeasure
      {l : List ℝ | ¬ (mass f (lspan S) - (1 - 2 * α) / 8 * max (mass f (lspan S)) ε ≤ med l ∧
        med l ≤ mass f (lspan S) + (1 - 2 * α) / 8 * max (mass f (lspan S)) ε)}
      ≤ ENNReal.ofReal (1 / 100) := by
  set x := 1 - 2 * α with hxd
  have hx : 0 < x := by linarith
  have hx1 : x ≤ 1 := by linarith
  set w := mass f (lspan S) with hw
  have hw0 : 0 ≤ w := mass_nonneg _ _
  set t := x / 8 * max w ε with ht
  set s := x * Real.sqrt ε with hs
  have hs0 : 0 < s := mul_pos hx (Real.sqrt_pos.mpr hε)
  have hM : 60 / s ≤ (MB α ε : ℝ) := Nat.le_ceil _
  have hM1 : 1 ≤ MB α ε := Nat.one_le_iff_ne_zero.mpr
    (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (div_pos (by norm_num) hs0)))
  set bad : ℝ → Bool := fun v => !decide (w - t ≤ v ∧ v ≤ w + t) with hbad
  have hgood : ∀ v : ℝ, |v - w| ≤ 2 * Real.pi * Real.sqrt (w * (1 - w)) / MB α ε
      + Real.pi ^ 2 / (MB α ε : ℝ) ^ 2 → bad v = false := by
    intro v hv
    have he := hv.trans (est_err w s _ hw0 hs0 hM)
    have hmax : ε ≤ max w ε := le_max_right _ _
    have hmaxw : w ≤ max w ε := le_max_left _ _
    have hmax0 : 0 ≤ max w ε := le_trans hε.le hmax
    have h1 : Real.sqrt w * s ≤ x * max w ε := by
      have h2 : Real.sqrt w * Real.sqrt ε ≤ max w ε := by
        calc Real.sqrt w * Real.sqrt ε ≤ Real.sqrt (max w ε) * Real.sqrt (max w ε) :=
              mul_le_mul (Real.sqrt_le_sqrt hmaxw) (Real.sqrt_le_sqrt hmax) (Real.sqrt_nonneg _)
                (Real.sqrt_nonneg _)
          _ = max w ε := Real.mul_self_sqrt hmax0
      calc Real.sqrt w * s = x * (Real.sqrt w * Real.sqrt ε) := by rw [hs]; ring
        _ ≤ x * max w ε := mul_le_mul_of_nonneg_left h2 hx.le
    have h3 : s ^ 2 ≤ x * max w ε := by
      rw [hs, mul_pow, Real.sq_sqrt hε.le]
      exact mul_le_mul (by nlinarith) hmax hε.le hx.le
    have h4 : 0 ≤ x * max w ε := mul_nonneg hx.le hmax0
    have h5 : |v - w| ≤ t := by
      refine he.trans ?_
      rw [ht]
      have : x / 8 * max w ε = (x * max w ε) / 8 := by ring
      rw [this]
      linarith
    obtain ⟨h6, h7⟩ := abs_le.mp h5
    have : w - t ≤ v ∧ v ≤ w + t := ⟨by linarith, by linarith⟩
    simp only [hbad]
    rw [decide_eq_true this]
    rfl
  have h := half_bad ans (.est S (MB α ε)) bad 25 (est_bad hAE S _ hM1 bad hgood)
  change (iidL ans (.est S (MB α ε)) 25).toOuterMeasure _ ≤ _
  have hsub : ∀ l : List ℝ, l ∈ (iidL ans (.est S (MB α ε)) 25).support →
      ¬ (w - t ≤ med l ∧ med l ≤ w + t) → 25 ≤ 2 * l.countP bad := by
    intro l hl hm
    have hlen : l.length = 25 := iid_length ans (.est S (MB α ε)) 25 l hl
    by_contra c
    apply hm
    refine med_mem l _ _ ?_
    have h1 := List.length_eq_countP_add_countP (fun v => decide (w - t ≤ v ∧ v ≤ w + t)) (l := l)
    have h2 : l.countP bad
        = l.countP (fun v => decide ¬ (decide (w - t ≤ v ∧ v ≤ w + t)) = true) := by
      congr 1
    omega
  refine le_trans ((PMF.toOuterMeasure_mono _ ?_).trans h) (ENNReal.ofReal_le_ofReal (by norm_num))
  intro l hl
  exact hsub l hl.2 hl.1

lemma countP_ofFn {m : ℕ} (g : Fin m → V n) (p : V n → Prop) [DecidablePred p] :
    (List.ofFn g).countP (fun s => decide (p s)) = (Finset.univ.filter fun i => p (g i)).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.countP_cons, ih (fun i => g i.succ), Fin.card_filter_univ_succ']
    simp only [Function.comp_def, decide_eq_true_eq]
    omega

lemma search_fail (m : ℕ) (hm : 16 ≤ m) : (3 / 4 : ℝ) ^ (4 * m) * 2 ^ m ≤ 1 / 100 := by
  have e : (3 / 4 : ℝ) ^ (4 * m) * 2 ^ m = (81 / 128) ^ m := by
    rw [pow_mul, ← mul_pow]; norm_num
  rw [e]
  refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm).trans (by norm_num)

/-- Yes case of phase B. -/
lemma phaseB_yes (hf : IsSign f) (hAE : AESpec f ans) (hS : SearchSpec f ans) (k : ℕ) (α ε : ℝ)
    (hk : 1 ≤ k) (hα0 : 0 ≤ α) (hα : α < 1 / 2) (hε : 0 < ε)
    (U : Submodule (ZMod 2) (V n)) (hU : Module.finrank (ZMod 2) U ≤ k) (hUm : mass f U ≤ 4 * α * ε)
    (S : List (V n)) (hSU : lspan S ≤ U) (hSm : mass f (lspan S) < Lam α k * ε) :
    (out ans (phaseB k α ε S)).toOuterMeasure {b | ¬ b = true} ≤ ENNReal.ofReal (1 / 25) := by
  classical
  set x := 1 - 2 * α with hxd
  have hx : 0 < x := by linarith
  have hx1 : x ≤ 1 := by linarith
  have h2x : 1 + 2 * α = 2 - x := by rw [hxd]; ring
  set w := mass f (lspan S) with hw
  have hmbig := mB_big α k hα0 hα
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set m := mB k α with hmd
  have hm16 : 16 ≤ m := by
    have : (16 : ℝ) ≤ m := by linarith [hmbig.1]
    exact_mod_cast this
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [phaseB, out_bind, show (1 / 25 : ℝ) = 1 / 100 + 3 / 100 by norm_num,
    ENNReal.ofReal_add (by norm_num) (by norm_num)]
  refine bind_le _ _ _ _ _ _ (estB hAE S α ε hα0 hα hε) fun l _ hl => ?_
  simp only [Set.mem_setOf_eq, not_not] at hl
  rw [← hw, ← hxd] at hl
  split_ifs with hacc
  · rw [out_pure, PMF.toOuterMeasure_pure_apply, if_neg (by simp)]
    exact zero_le
  push Not at hacc
  rw [h2x] at hacc
  have hw7 : 7 * ε / 8 < w := phaseB_mass x ε w (med l) hx hx1 hε hl.2 hacc
  have hwpos : 0 < w := lt_trans (by positivity) hw7
  have hmed : 0 < med l := lt_trans (mul_pos (by linarith) hε) hacc
  have hest := est_ratio x ε w (med l) hx hε hw7 hl.2
  set τ := (1 + 2 * α) * (ε / med l) * m with hτd
  obtain ⟨r, hr, hr1, hd⟩ := search_draws hS S (7 * ε / 8) (by positivity) (hw ▸ hw7.le)
  set E : Set (Fin m → V n) := {g | ¬ Fits k S (List.ofFn g) τ} with hE
  have hc := collect_bad ans S (7 * ε / 8) r (cond f (lspan S)) hd hr hr1 (cond_nonneg _)
    (sum_cond (hw ▸ hwpos)) (4 * m) m E
  -- the second-moment bound
  set p := 4 * α * ε / w with hp
  have hmargin : 5 / 7 * x * (ε / w) * m ≤ τ - m * p := by
    have h1 : (1 - x / 7) / w ≤ 1 / med l := by
      rw [div_le_div_iff₀ hwpos hmed, one_mul]
      have h2 : (1 - x / 7) * med l ≤ (1 - x / 7) * ((1 + x / 7) * w) :=
        mul_le_mul_of_nonneg_left hest (by linarith)
      nlinarith [mul_nonneg (sq_nonneg x) hwpos.le]
    have h3 : (1 + 2 * α) * (1 - x / 7) * (ε / w * m) ≤ τ := by
      have h4 := mul_le_mul_of_nonneg_left h1
        (show 0 ≤ (1 + 2 * α) * ε * m by positivity)
      calc (1 + 2 * α) * (1 - x / 7) * (ε / w * m) = (1 + 2 * α) * ε * m * ((1 - x / 7) / w) := by ring
        _ ≤ (1 + 2 * α) * ε * m * (1 / med l) := h4
        _ = τ := by rw [hτd]; ring
    have h5 := mul_le_mul_of_nonneg_right (yes_margin α) (show 0 ≤ ε / w * m by positivity)
    rw [← hxd] at h5
    have h6 : (m : ℝ) * p = 4 * α * (ε / w * m) := by rw [hp]; ring
    nlinarith
  have hmarg0 : 0 < 5 / 7 * x * (ε / w) * m := by positivity
  have hmean : ∑ s, (if s ∉ U then cond f (lspan S) s else 0) ≤ p := by
    have : ∑ s, (if s ∉ U then cond f (lspan S) s else 0) = mass f U / w := by
      rw [hw, ← sum_cond_out hSU]
      exact Finset.sum_congr rfl fun s _ => by split_ifs <;> rfl
    rw [this, hp]
    exact div_le_div_of_nonneg_right hUm hwpos.le
  have hsm := second_moment_tail (cond f (lspan S)) (cond_nonneg _) (sum_cond (hw ▸ hwpos))
    (fun s => s ∉ U) m τ p hmean (by linarith)
  have hsm2 : (m : ℝ) * p / (τ - m * p) ^ 2 ≤ 1 / 50 := by
    have hp0 : 0 ≤ p := by positivity
    have h1 : (m : ℝ) * p / (τ - m * p) ^ 2 ≤ m * p / (5 / 7 * x * (ε / w) * m) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hmarg0.le hmargin 2)
    have h2 : (m : ℝ) * p = 4 * α * ε * m / w := by rw [hp]; ring
    rw [h2, second_moment_eq α ε w m x hε hwpos hmpos hx] at h1
    rw [h2]
    refine h1.trans ((second_moment_le α ε w m x (Lam α k) hα0 hε hwpos hmpos hx hSm.le).trans ?_)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hl1 := mB_ge α k
    rw [← hxd, ← hmd] at hl1
    have hl2 := ell_ge α k hα0 hα
    have hΛ := Lam_ge α k
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hl1
    have h3 : 128 * Lam α k * 1 * (23 / 10) ≤ 128 * Lam α k * k * ell α k :=
      mul_le_mul (mul_le_mul_of_nonneg_left hkr (by positivity)) hl2 (by norm_num) (by positivity)
    have h4 : α * Lam α k ≤ 1 / 2 * Lam α k := mul_le_mul_of_nonneg_right hα.le (by positivity)
    nlinarith
  have hEsub : iidPr (cond f (lspan S)) m E
      ≤ iidPr (cond f (lspan S)) m {g | τ < cnt (fun s => s ∉ U) g Finset.univ} := by
    refine Finset.sum_le_sum fun g _ => Set.indicator_le_indicator_of_subset ?_
      (fun _ => Finset.prod_nonneg fun _ _ => cond_nonneg _ _) g
    intro g hg
    by_contra c
    have c' : (cnt (fun s => s ∉ U) g Finset.univ : ℝ) ≤ τ := not_lt.mp c
    apply hg
    have hsup : lspan S ⊔ U = U := sup_eq_right.mpr hSU
    refine ⟨U, by rw [hsup]; exact hU, inferInstance, ?_⟩
    rw [countP_ofFn g (fun s => s ∉ lspan S ⊔ U)]
    refine le_trans (le_of_eq ?_) c'
    unfold cnt
    simp only [hsup]
  rw [out_bind]
  have hfin : (3 / 4 : ℝ) ^ (4 * m) * 2 ^ m + iidPr (cond f (lspan S)) m E ≤ 3 / 100 := by
    have := search_fail m hm16
    linarith
  refine le_trans ?_ (hc.trans (ENNReal.ofReal_le_ofReal hfin))
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  refine ENNReal.tsum_le_tsum fun o => ?_
  by_cases ho : o ∈ badSet m E
  · rw [Set.indicator_of_mem ho]
    refine mul_le_of_le_one_right' ?_
    refine le_trans (MeasureTheory.measure_mono (Set.subset_univ _))
      (le_of_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)))
  · simp only [badSet, Set.mem_setOf_eq, not_forall] at ho
    obtain ⟨g, rfl, hg⟩ := ho
    have hfit : Fits k S (List.ofFn g) τ := not_not.mp hg
    simp only [out_pure, PMF.toOuterMeasure_pure_apply]
    rw [if_neg (by simpa using hfit), mul_zero]
    exact zero_le

/-- At most `dim` many of the samples are needed to span `W` and the samples in a set `I`. -/
lemma exists_small_span {m : ℕ} (W : Submodule (ZMod 2) (V n)) (g : Fin m → V n) (I : Finset (Fin m)) :
    ∃ J ⊆ I, J.card + Module.finrank (ZMod 2) W
        ≤ Module.finrank (ZMod 2) ↥(W ⊔ Submodule.span (ZMod 2) (g '' J)) ∧
      ∀ i ∈ I, g i ∈ W ⊔ Submodule.span (ZMod 2) (g '' J) := by
  classical
  induction I using Finset.induction with
  | empty => exact ⟨∅, le_rfl, by simpa using Submodule.finrank_mono (le_sup_left : W ≤ _), by simp⟩
  | insert a I ha ih =>
    obtain ⟨J, hJI, hcard, hmem⟩ := ih
    by_cases h : g a ∈ W ⊔ Submodule.span (ZMod 2) (g '' J)
    · refine ⟨J, hJI.trans (Finset.subset_insert _ _), hcard, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact h
      · exact hmem i hi
    · have hle : W ⊔ Submodule.span (ZMod 2) (g '' J)
          ≤ W ⊔ Submodule.span (ZMod 2) (g '' (insert a J : Finset (Fin m))) :=
        sup_le_sup_left (Submodule.span_mono (Set.image_mono
          (Finset.coe_subset.mpr (Finset.subset_insert _ _)))) _
      have hga : g a ∈ W ⊔ Submodule.span (ZMod 2) (g '' (insert a J : Finset (Fin m))) :=
        Submodule.mem_sup_right (Submodule.subset_span
          ⟨a, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), rfl⟩)
      refine ⟨insert a J, Finset.insert_subset_insert _ hJI, ?_, fun i hi => ?_⟩
      · have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle fun e => h (e ▸ hga))
        have := Finset.card_insert_le a J
        omega
      · rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hga
        · exact hle (hmem i hi)

/-- The union bound over the sets `J` of at most `k` samples. -/
lemma fits_prob (k : ℕ) (α ε : ℝ) (hk : 1 ≤ k) (hα0 : 0 ≤ α) (hα : α < 1 / 2) (hε : 0 < ε)
    (hf : IsSign f) (hno : NoInst f k ε) (S : List (V n))
    (hSm : mass f (lspan S) < Lam α k * ε) (hw2 : 2 * ε ≤ mass f (lspan S)) (wh : ℝ)
    (hwh : (1 - (1 - 2 * α) / 8) * mass f (lspan S) ≤ wh) :
    iidPr (cond f (lspan S)) (mB k α)
      {g | Fits k S (List.ofFn g) ((1 + 2 * α) * (ε / wh) * mB k α)} ≤ 1 / 20 := by
  classical
  set x := 1 - 2 * α with hxd
  have hx : 0 < x := by linarith
  have hx1 : x ≤ 1 := by linarith
  have h2x : 1 + 2 * α = 2 - x := by rw [hxd]; ring
  set W := lspan S with hW
  set w := mass f W with hw
  have hwpos : 0 < w := by linarith
  set m := mB k α with hmd
  have hmbig := mB_big α k hα0 hα
  rw [← hmd, ← hxd] at hmbig
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkm : k ≤ m := by
    have : (k : ℝ) ≤ m := by linarith [hmbig.1]
    exact_mod_cast this
  have hkmr : (k : ℝ) ≤ m := by exact_mod_cast hkm
  set τ := (1 + 2 * α) * (ε / wh) * m with hτd
  set p0 := 2 * ε / w with hp0
  have hp00 : 0 ≤ p0 := by positivity
  have hp01 : p0 ≤ 1 := (div_le_one hwpos).mpr hw2
  set θ := x / 4 with hθ
  have hθ0 : 0 ≤ θ := by positivity
  set T : Finset (Fin m) → (Fin m → V n) → V n → Prop :=
    fun J g b => b ∈ W ⊔ Submodule.span (ZMod 2) (g '' J) with hT
  set EJ : Finset (Fin m) → Set (Fin m → V n) := fun J =>
    {g | p0 ≤ ∑ b, (if T J g b then 0 else cond f W b) ∧ (cnt (fun b => ¬ T J g b) g Jᶜ : ℝ) ≤ τ}
    with hEJ
  set 𝒥 := Finset.univ.filter fun J : Finset (Fin m) => J.card ≤ k with h𝒥
  have hcover : ∀ g : Fin m → V n, Fits k S (List.ofFn g) τ → ∃ J ∈ 𝒥, g ∈ EJ J := by
    rintro g ⟨U, hdim, inst, hcount⟩
    rw [← hW] at hdim
    obtain ⟨J, hJI, hcard, hmem⟩ :=
      exists_small_span W g (Finset.univ.filter fun i => g i ∈ W ⊔ U)
    have hTle : W ⊔ Submodule.span (ZMod 2) (g '' J) ≤ W ⊔ U := by
      refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
      rintro _ ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.mp (hJI hi)).2
    have hTdim := (Submodule.finrank_mono hTle).trans hdim
    refine ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_, ?_⟩
    · have hN := fact_N hf hno _ hTdim
      have : ∑ b, (if T J g b then 0 else cond f W b)
          = mass f (W ⊔ Submodule.span (ZMod 2) (g '' J)) / w := by
        rw [hw, ← sum_cond_out (le_sup_left : W ≤ W ⊔ Submodule.span (ZMod 2) (g '' J))]
      rw [this, hp0]
      exact div_le_div_of_nonneg_right hN hwpos.le
    · have hcount' : ((List.ofFn g).countP (fun s => decide (s ∉ W ⊔ U)) : ℝ) ≤ τ := by
        convert hcount
      rw [countP_ofFn g (fun s => s ∉ W ⊔ U)] at hcount'
      refine le_trans ?_ hcount'
      unfold cnt
      exact_mod_cast Finset.card_le_card fun i hi => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => ?_⟩
        simp only [Finset.mem_filter] at hi
        exact hi.2 (hmem i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, c⟩))
  have hunion : iidPr (cond f W) m {g | Fits k S (List.ofFn g) τ}
      ≤ ∑ J ∈ 𝒥, iidPr (cond f W) m (EJ J) := by
    unfold iidPr
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun g _ => ?_
    have h0 : ∀ J, 0 ≤ (EJ J).indicator (fun g => ∏ i, cond f W (g i)) g := fun J =>
      Set.indicator_nonneg (fun _ _ => Finset.prod_nonneg fun _ _ => cond_nonneg _ _) _
    by_cases h : g ∈ {g : Fin m → V n | Fits k S (List.ofFn g) τ}
    · obtain ⟨J, hJ, hg⟩ := hcover g h
      rw [Set.indicator_of_mem h]
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun J _ => h0 J) hJ)
      rw [Set.indicator_of_mem hg]
    · rw [Set.indicator_of_notMem h]
      exact Finset.sum_nonneg fun J _ => h0 J
  set B := Real.exp (-(x ^ 2 * ((m : ℝ) - k) / (16 * Lam α k))) with hB
  have hτ : τ ≤ (1 - θ) * p0 * ((m : ℝ) - k) := by
    have h := no_threshold x ε w wh m k hx hx1 hε hwpos hwh (Nat.cast_nonneg k) hkmr hmbig.2
    rw [hτd, h2x, hθ, hp0]; exact h
  have heach : ∀ J ∈ 𝒥, iidPr (cond f W) m (EJ J) ≤ B := by
    intro J hJ
    have hJk : J.card ≤ k := (Finset.mem_filter.mp hJ).2
    have h := lower_tail (cond f W) (cond_nonneg _) (sum_cond (hw ▸ hwpos)) m J (T J)
      (fun a b hab s => by
        have : a '' (J : Set (Fin m)) = b '' J := Set.image_congr fun i hi => hab i hi
        simp only [hT, this])
      τ θ p0 hθ0 hp01
    refine le_trans (le_of_eq (by simp only [hEJ])) (h.trans ?_)
    have he1 : Real.exp (-θ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hq := exp_neg_le_quad θ hθ0
    set c := 1 - (1 - Real.exp (-θ)) * p0 with hc
    have hc0 : 0 ≤ c := by
      have h1 : (1 - Real.exp (-θ)) * p0 ≤ (1 - Real.exp (-θ)) * 1 :=
        mul_le_mul_of_nonneg_left hp01 (by linarith)
      have := Real.exp_pos (-θ)
      rw [hc]; linarith
    have hc1 : c ≤ 1 := by
      have := mul_nonneg (sub_nonneg.mpr he1) hp00
      rw [hc]; linarith
    have h1 : c ^ (m - J.card) ≤ Real.exp (-((1 - Real.exp (-θ)) * p0)) ^ (m - k) := by
      refine (pow_le_pow_of_le_one hc0 hc1 (by omega)).trans (pow_le_pow_left₀ hc0 ?_ _)
      have := Real.add_one_le_exp (-((1 - Real.exp (-θ)) * p0))
      rw [hc]; linarith
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, hB]
    refine Real.exp_le_exp.mpr ?_
    rw [Nat.cast_sub hkm]
    have hmk : (0 : ℝ) ≤ (m : ℝ) - k := by linarith
    have h2 : θ - θ ^ 2 / 2 ≤ 1 - Real.exp (-θ) := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hp00 hmk)
    have h4 := mul_le_mul_of_nonneg_left hτ hθ0
    have h5 := tail_exponent x ε w (Lam α k) m k hε hwpos
      (lt_of_lt_of_le (by norm_num) (Lam_ge α k)) hSm.le hkmr
    rw [← hp0] at h5
    have h6 : x ^ 2 / 32 * p0 * ((m : ℝ) - k) = θ ^ 2 / 2 * (p0 * ((m : ℝ) - k)) := by rw [hθ]; ring
    nlinarith
  refine hunion.trans ((Finset.sum_le_sum heach).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have h1 := card_small_sets m k hk hkm
  have h2 := union_num α k hk hα0 hα
  rw [← hmd, ← hxd, ← hB] at h2
  exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans h2

/-- No case of phase B. -/
lemma phaseB_no (hf : IsSign f) (hAE : AESpec f ans) (hS : SearchSpec f ans) (k : ℕ) (α ε : ℝ)
    (hk : 1 ≤ k) (hα0 : 0 ≤ α) (hα : α < 1 / 2) (hε : 0 < ε) (hno : NoInst f k ε)
    (S : List (V n)) (hdim : Module.finrank (ZMod 2) (lspan S) ≤ k)
    (hSm : mass f (lspan S) < Lam α k * ε) :
    (out ans (phaseB k α ε S)).toOuterMeasure {b | ¬ b = false} ≤ ENNReal.ofReal (7 / 100) := by
  classical
  set x := 1 - 2 * α with hxd
  have hx : 0 < x := by linarith
  have hx1 : x ≤ 1 := by linarith
  have h2x : 1 + 2 * α = 2 - x := by rw [hxd]; ring
  set w := mass f (lspan S) with hw
  have hw2 : 2 * ε ≤ w := fact_N hf hno _ hdim
  have hwpos : 0 < w := by linarith
  have hmbig := mB_big α k hα0 hα
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hfp := fits_prob k α ε hk hα0 hα hε hf hno S (hw ▸ hSm) (hw ▸ hw2)
  rw [← hw, ← hxd] at hfp
  set m := mB k α with hmd
  have hm16 : 16 ≤ m := by
    have : (16 : ℝ) ≤ m := by linarith [hmbig.1]
    exact_mod_cast this
  rw [phaseB, out_bind, show (7 / 100 : ℝ) = 1 / 100 + 6 / 100 by norm_num,
    ENNReal.ofReal_add (by norm_num) (by norm_num)]
  refine bind_le _ _ _ _ _ _ (estB hAE S α ε hα0 hα hε) fun l _ hl => ?_
  simp only [Set.mem_setOf_eq, not_not] at hl
  rw [← hw, ← hxd] at hl
  have hlow : (1 - x / 8) * w ≤ med l := by
    have : max w ε = w := max_eq_left (by linarith)
    rw [this] at hl
    linarith [hl.1]
  have hrej := no_estimate x ε w (med l) hx hx1 hε hw2 hlow
  rw [if_neg (by rw [h2x]; exact not_le.mpr hrej)]
  set τ := (1 + 2 * α) * (ε / med l) * m with hτd
  have h78 : 7 * ε / 8 ≤ w := by linarith
  obtain ⟨r, hr, hr1, hd⟩ := search_draws hS S (7 * ε / 8) (by positivity) (hw ▸ h78)
  set E : Set (Fin m → V n) := {g | Fits k S (List.ofFn g) τ} with hE
  have hc := collect_bad ans S (7 * ε / 8) r (cond f (lspan S)) hd hr hr1 (cond_nonneg _)
    (sum_cond (hw ▸ hwpos)) (4 * m) m E
  rw [out_bind]
  have hfin : (3 / 4 : ℝ) ^ (4 * m) * 2 ^ m + iidPr (cond f (lspan S)) m E ≤ 6 / 100 := by
    have h1 := search_fail m hm16
    have h2 : iidPr (cond f (lspan S)) m E ≤ 1 / 20 := hfp (med l) hlow
    linarith
  refine le_trans ?_ (hc.trans (ENNReal.ofReal_le_ofReal hfin))
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  refine ENNReal.tsum_le_tsum fun o => ?_
  by_cases ho : o ∈ badSet m E
  · rw [Set.indicator_of_mem ho]
    refine mul_le_of_le_one_right' ?_
    refine le_trans (MeasureTheory.measure_mono (Set.subset_univ _))
      (le_of_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)))
  · simp only [badSet, Set.mem_setOf_eq, not_forall] at ho
    obtain ⟨g, rfl, hg⟩ := ho
    have hfit : ¬ Fits k S (List.ofFn g) τ := hg
    simp only [out_pure, PMF.toOuterMeasure_pure_apply]
    rw [if_neg (by simpa using hfit), mul_zero]
    exact zero_le

/-! ## Correctness -/

lemma two_thirds {P : PMF Bool} (b : Bool) (h : P.toOuterMeasure {c | ¬ c = b} ≤ ENNReal.ofReal (1 / 3)) :
    ENNReal.ofReal (2 / 3) ≤ P.toOuterMeasure {b} := by
  have h1 : P.toOuterMeasure {b} + P.toOuterMeasure {c | ¬ c = b} = 1 := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add, ← P.tsum_coe]
    refine tsum_congr fun c => ?_
    by_cases hc : c = b <;> simp [hc]
  have h2 : ENNReal.ofReal (2 / 3) + ENNReal.ofReal (1 / 3) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have h3 : (1 : ℝ≥0∞) ≤ P.toOuterMeasure {b} + ENNReal.ofReal (1 / 3) := by
    rw [← h1]; gcongr
  rw [← h2] at h3
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h3

/-- **Theorem 1, correctness.** For every `f : F₂ⁿ → {−1, 1}` and all answer laws meeting the specifications
of amplitude estimation and of the capped search, the tester accepts a yes instance and rejects a no instance
with probability at least `2/3`. -/
theorem tester_correct (n k : ℕ) (α ε : ℝ) (hk : 1 ≤ k) (hα0 : 0 ≤ α) (hα : α < 1 / 2) (hε : 0 < ε)
    (f : V n → ℝ) (hf : IsSign f) (ans : (q : Qry n) → PMF (Ans n q)) (hAE : AESpec f ans)
    (hS : SearchSpec f ans) :
    (YesInst f k α ε → ENNReal.ofReal (2 / 3) ≤ (out ans (tester n k α ε)).toOuterMeasure {true}) ∧
    (NoInst f k ε → ENNReal.ofReal (2 / 3) ≤ (out ans (tester n k α ε)).toOuterMeasure {false}) := by
  have hΛ := Lam_ge α k
  set L := Lam α k * ε with hLd
  have hL : 0 < L := mul_pos (by linarith) hε
  have h0 : lspan ([] : List (V n)) = ⊥ := by simp [lspan]
  have hA : ((k + 1 : ℕ) : ℝ) * (1 / (100 * (k + 1))) = 1 / 100 := by
    push_cast; field_simp
  constructor
  · rintro ⟨g, hg, hgk, hdist⟩
    refine two_thirds true ?_
    have hUm : mass f (fspan g) ≤ 4 * α * ε := fact_Y hf hg hdist
    have hUm2 : mass f (fspan g) < L / 2 := by
      have h1 : α * ε < 1 / 2 * ε := mul_lt_mul_of_pos_right hα hε
      have h2 : 4 * ε ≤ Lam α k * ε := mul_le_mul_of_nonneg_right hΛ hε.le
      nlinarith
    have hρ : mass f (fspan g) / (L / 2) ≤ 1 / (10 * k) := by
      refine (div_le_div_of_nonneg_right hUm (by linarith)).trans ?_
      exact phaseA_ratio α ε (Lam α k) k hk hα0 hε (by linarith) (Lam_ge' α k)
    have hpA := phaseA_yes (ans := ans) hAE hS k L (1 / (10 * k)) hL (by positivity) (fspan g) hgk hUm2 hρ
      (k + 1) [] (by rw [h0]; exact bot_le) (by omega)
    have hd0 : Module.finrank (ZMod 2) (lspan ([] : List (V n))) = 0 := by rw [h0]; simp
    have hkr : (k : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      positivity
    have hB : (k : ℝ) * (1 / (10 * k)) = 1 / 10 := by field_simp
    rw [hd0, hA, Nat.sub_zero, hB] at hpA
    rw [tester_eq, out_bind, ← hLd]
    refine le_trans (bind_le _ _ _ _ _ (ENNReal.ofReal (1 / 25)) hpA fun r _ hr => ?_) ?_
    · simp only [Set.mem_setOf_eq, not_not] at hr
      obtain ⟨S, rfl, hSU, hSm⟩ := hr
      exact phaseB_yes hf hAE hS k α ε hk hα0 hα hε (fspan g) hgk hUm S hSU hSm
    · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
  · intro hno
    refine two_thirds false ?_
    have hpA := phaseA_no (ans := ans) hAE hS k L hL (k + 1) [] (by rw [h0]; simp)
    rw [hA] at hpA
    rw [tester_eq, out_bind, ← hLd]
    refine le_trans (bind_le _ _ _ _ _ (ENNReal.ofReal (7 / 100)) hpA fun r _ hr => ?_) ?_
    · simp only [Set.mem_setOf_eq, not_not] at hr
      rcases hr with rfl | ⟨S, rfl, hdim, hSm⟩
      · simp only [out_pure, PMF.toOuterMeasure_pure_apply]
        rw [if_neg (by simp)]
        exact zero_le
      · exact phaseB_no hf hAE hS k α ε hk hα0 hα hε hno S hdim hSm
    · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)

/-! ## Query count -/

section Cost

variable {γ δ : Type} {cost : Qry n → ℕ}

lemma cost_bind {p : Prog (Qry n) (Ans n) γ} {F : γ → Prog (Qry n) (Ans n) δ} {a b : ℕ}
    (hp : CostLE cost p a) (hF : ∀ x, CostLE cost (F x) b) : CostLE cost (p.bind F) (a + b) := by
  induction hp with
  | pure x m => exact CostLE.mono _ (hF x) (Nat.le_add_left _ _)
  | query q κ m hq _ ih =>
    refine CostLE.query q _ _ (le_trans hq (Nat.le_add_right _ _)) fun r => ?_
    exact CostLE.mono _ (ih r) (by omega)

lemma cost_reps (q : Qry n) (N : ℕ) : CostLE cost (reps q N) (N * cost q) := by
  induction N with
  | zero => exact CostLE.pure _ _
  | succ N ih =>
    have e : (N + 1) * cost q = N * cost q + cost q := Nat.succ_mul _ _
    refine CostLE.query q _ _ (by omega) fun r => ?_
    have h := cost_bind (F := fun l => Prog.pure (r :: l)) (b := 0) ih fun _ => CostLE.pure _ _
    exact CostLE.mono _ h (by omega)

lemma cost_collect (S : List (V n)) (p : ℝ) (N m : ℕ) :
    CostLE cost (collect S p N m) (N * cost (Qry.samp S p)) := by
  induction N generalizing m with
  | zero => cases m <;> exact CostLE.pure _ _
  | succ N ih =>
    cases m with
    | zero => exact CostLE.pure _ _
    | succ m =>
      have e : (N + 1) * cost (Qry.samp S p) = N * cost (Qry.samp S p) + cost (Qry.samp S p) := Nat.succ_mul _ _
      refine CostLE.query (Qry.samp S p) _ _ (by omega) fun r => ?_
      have hle : N * cost (Qry.samp S p) ≤ (N + 1) * cost (Qry.samp S p) - cost (Qry.samp S p) := by omega
      cases r with
      | none => exact CostLE.mono _ (ih (m + 1)) hle
      | some s =>
        have h := cost_bind (F := fun o => Prog.pure (o.map (s :: ·))) (b := 0) (ih m)
          fun _ => CostLE.pure _ _
        exact CostLE.mono _ h hle

end Cost

/-- Cost of one round of phase A. -/
noncomputable def roundCost (c : ℝ) (k : ℕ) (L : ℝ) : ℕ :=
  tD k * (2 * MA L + 1) + tS k * ⌈c / Real.sqrt (L / 2)⌉₊

lemma cost_phaseA (c : ℝ) (k : ℕ) (L : ℝ) (fuel : ℕ) (S : List (V n)) :
    CostLE (qcost c) (phaseA k L fuel S) (fuel * roundCost c k L) := by
  induction fuel generalizing S with
  | zero => exact CostLE.pure _ _
  | succ fuel ih =>
    have e : (fuel + 1) * roundCost c k L
        = tD k * (2 * MA L + 1) + (tS k * ⌈c / Real.sqrt (L / 2)⌉₊ + fuel * roundCost c k L) := by
      rw [Nat.succ_mul]; unfold roundCost; ring
    rw [e, phaseA]
    refine cost_bind (cost_reps (n := n) (cost := qcost c) (.est S (MA L)) (tD k)) fun l => ?_
    split_ifs
    · refine cost_bind (cost_collect (cost := qcost c) S (L / 2) (tS k) 1) fun o => ?_
      split
      · split_ifs
        · exact ih _
        · exact CostLE.pure _ _
      · exact CostLE.pure _ _
    · exact CostLE.pure _ _

/-- The query bound of the tester before simplification. -/
noncomputable def rawCost (c : ℝ) (k : ℕ) (α ε : ℝ) : ℕ :=
  (k + 1) * roundCost c k (Lam α k * ε) + (25 * (2 * MB α ε + 1) + 4 * mB k α * ⌈c / Real.sqrt (7 * ε / 8)⌉₊)

lemma cost_tester (c : ℝ) (n k : ℕ) (α ε : ℝ) : CostLE (qcost c) (tester n k α ε) (rawCost c k α ε) := by
  rw [tester_eq]
  refine cost_bind (cost_phaseA c k _ _ _) fun r => ?_
  cases r with
  | none => exact CostLE.pure _ _
  | some S =>
    refine cost_bind (cost_reps (n := n) (cost := qcost c) (.est S (MB α ε)) 25) fun l => ?_
    split_ifs
    · exact CostLE.pure _ _
    · refine CostLE.mono _ (cost_bind (b := 0)
        (cost_collect (cost := qcost c) S (7 * ε / 8) (4 * mB k α) (mB k α)) fun o => ?_)
        (le_of_eq (Nat.add_zero _))
      cases o <;> exact CostLE.pure _ _

/-- The two terms of the query bound: `k(1+αk) ln(e(1+αk)/x)/(x²√ε)` and `k ln(k+1)/√ε`. -/
noncomputable def T1 (k : ℕ) (α ε : ℝ) : ℝ :=
  k * (1 + α * k) / ((1 - 2 * α) ^ 2 * Real.sqrt ε) * Real.log (Real.exp 1 * (1 + α * k) / (1 - 2 * α))

noncomputable def T2 (k : ℕ) (ε : ℝ) : ℝ := k * Real.log (k + 1) / Real.sqrt ε

set_option maxHeartbeats 1000000 in
lemma rawCost_le (c : ℝ) (hc : 0 ≤ c) (k : ℕ) (α ε : ℝ) (hk : 1 ≤ k) (hα0 : 0 ≤ α) (hα : α < 1 / 2)
    (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    (rawCost c k α ε : ℝ) ≤ 500000 * (1 + c) * (T1 k α ε + T2 k ε) := by
  have hx : 0 < 1 - 2 * α := by linarith
  have hx1 : 1 - 2 * α ≤ 1 := by linarith
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hΛ := Lam_ge α k
  have hsε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hsε1 : Real.sqrt ε ≤ 1 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hu : 1 ≤ 1 / Real.sqrt ε := by
    rw [le_div_iff₀ hsε, one_mul]; exact hsε1
  set u := 1 / Real.sqrt ε with hud
  have hu0 : 0 ≤ u := by positivity
  have hlk : 69 / 100 ≤ Real.log (k + 1) := by
    have h1 : Real.log 2 ≤ Real.log (k + 1) := Real.log_le_log (by norm_num) (by linarith)
    have := Real.log_two_gt_d9
    linarith
  set lk := Real.log (k + 1) with hlkd
  have hlog2 : ∀ B : ℝ, 0 < B → ∀ t : ℝ, Real.log B ≤ t * Real.log 2 →
      Real.log (B * (k + 1)) ≤ t * Real.log 2 + lk := by
    intro B hB t ht
    rw [Real.log_mul hB.ne' (by positivity)]
    linarith
  have h200 : Real.log 200 ≤ 8 * Real.log 2 := by
    have : Real.log 200 ≤ Real.log (2 ^ 8) := Real.log_le_log (by norm_num) (by norm_num)
    rwa [Real.log_pow] at this
  have h400 : Real.log 400 ≤ 9 * Real.log 2 := by
    have : Real.log 400 ≤ Real.log (2 ^ 9) := Real.log_le_log (by norm_num) (by norm_num)
    rwa [Real.log_pow] at this
  have htD : (tD k : ℝ) ≤ 47 * lk := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 5 * Real.log (200 * (k + 1)) from
      mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))
    have h2 := hlog2 200 (by norm_num) 8 h200
    have := Real.log_two_lt_d9
    unfold tD
    linarith
  have htS : (tS k : ℝ) ≤ 42 * lk := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 4 * Real.log (400 * (k + 1)) from
      mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))
    have h2 := hlog2 400 (by norm_num) 9 h400
    have := Real.log_two_lt_d9
    unfold tS
    linarith
  have hMA : (MA (Lam α k * ε) : ℝ) ≤ 31 * u := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 60 / Real.sqrt (Lam α k * ε) by positivity)
    have h2 : 2 * Real.sqrt ε ≤ Real.sqrt (Lam α k * ε) := by
      rw [Real.le_sqrt (by positivity) (mul_nonneg (by linarith) hε.le), mul_pow, Real.sq_sqrt hε.le]
      exact mul_le_mul_of_nonneg_right (by linarith) hε.le
    have h3 : 60 / Real.sqrt (Lam α k * ε) ≤ 30 * u := by
      refine (div_le_div_of_nonneg_left (by norm_num) (by positivity) h2).trans_eq ?_
      rw [hud]; ring
    unfold MA
    linarith
  have hsA : (⌈c / Real.sqrt (Lam α k * ε / 2)⌉₊ : ℝ) ≤ (c + 1) * u := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ c / Real.sqrt (Lam α k * ε / 2) by positivity)
    have h2 : Real.sqrt ε ≤ Real.sqrt (Lam α k * ε / 2) :=
      Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_right hΛ hε.le])
    have h3 : c / Real.sqrt (Lam α k * ε / 2) ≤ c * u := by
      refine (div_le_div_of_nonneg_left hc hsε h2).trans_eq ?_
      rw [hud]; ring
    linarith
  have hsB : (⌈c / Real.sqrt (7 * ε / 8)⌉₊ : ℝ) ≤ 10 / 9 * (c + 1) * u := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ c / Real.sqrt (7 * ε / 8) by positivity)
    have h2 : 9 / 10 * Real.sqrt ε ≤ Real.sqrt (7 * ε / 8) := by
      rw [Real.le_sqrt (by positivity) (by positivity), mul_pow, Real.sq_sqrt hε.le]
      linarith
    have h3 : c / Real.sqrt (7 * ε / 8) ≤ 10 / 9 * c * u := by
      refine (div_le_div_of_nonneg_left hc (by positivity) h2).trans_eq ?_
      rw [hud]; ring
    nlinarith
  -- phase A
  have hR : (roundCost c k (Lam α k * ε) : ℝ) ≤ (47 * 63 + 42 * (c + 1)) * (lk * u) := by
    unfold roundCost
    push_cast
    have h1 : (2 * (MA (Lam α k * ε) : ℝ) + 1) ≤ 63 * u := by linarith
    have h2 := mul_le_mul htD h1 (by positivity) (by positivity)
    have h3 := mul_le_mul htS hsA (by positivity) (by positivity)
    nlinarith
  have hT2 : T2 k ε = k * lk * u := by
    unfold T2; rw [hud, ← hlkd]; ring
  have hPA : (((k + 1) * roundCost c k (Lam α k * ε) : ℕ) : ℝ) ≤ 7000 * (1 + c) * T2 k ε := by
    push_cast
    have h1 : ((k : ℝ) + 1) * roundCost c k (Lam α k * ε)
        ≤ (2 * k) * ((47 * 63 + 42 * (c + 1)) * (lk * u)) :=
      mul_le_mul (by linarith) hR (Nat.cast_nonneg _) (by positivity)
    have h2 : 0 ≤ (k : ℝ) * lk * u := by
      have : 0 ≤ lk := by linarith
      positivity
    rw [hT2]
    nlinarith [mul_nonneg hc h2]
  -- phase B
  set l' := Real.log (Real.exp 1 * (1 + α * k) / (1 - 2 * α)) with hl'
  have hak : 0 ≤ α * k := mul_nonneg hα0 (Nat.cast_nonneg k)
  have hl'eq : l' = 1 + Real.log (1 + α * k) - Real.log (1 - 2 * α) := by
    rw [hl', Real.log_div (by positivity) hx.ne', Real.log_mul (Real.exp_pos 1).ne' (by positivity),
      Real.log_exp]
  have hlx : Real.log (1 - 2 * α) ≤ 0 := Real.log_nonpos hx.le hx1
  have hl1 : 0 ≤ Real.log (1 + α * k) := Real.log_nonneg (by linarith)
  have hl'1 : 1 ≤ l' := by rw [hl'eq]; linarith
  have hΛle : Lam α k ≤ 80 * (1 + α * k) := by
    unfold Lam
    exact max_le (by linarith) (by nlinarith)
  have hell : ell α k ≤ 6 * l' := by
    have h1 : Real.log (Lam α k) ≤ Real.log 80 + Real.log (1 + α * k) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by linarith) hΛle
    have h2 : Real.log 80 ≤ 7 * Real.log 2 := by
      have : Real.log 80 ≤ Real.log (2 ^ 7) := Real.log_le_log (by norm_num) (by norm_num)
      rwa [Real.log_pow] at this
    have := Real.log_two_lt_d9
    rw [ell_eq α k hα, hl'eq]
    linarith
  set P := k * (1 + α * k) / (1 - 2 * α) ^ 2 * l' with hP
  have hT1 : T1 k α ε = P * u := by
    unfold T1; rw [hP, hud, ← hl']; field_simp
  have hx2 : (1 - 2 * α) ^ 2 ≤ 1 := pow_le_one₀ hx.le hx1
  have hP1 : 1 ≤ P := by
    have h1 : 1 ≤ k * (1 + α * k) / (1 - 2 * α) ^ 2 := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact hx2.trans (one_le_mul_of_one_le_of_one_le hkr (by linarith))
    exact one_le_mul_of_one_le_of_one_le h1 hl'1
  have hm : (mB k α : ℝ) ≤ 61441 * P := by
    have hl0 : 0 ≤ ell α k := le_trans (by norm_num) (ell_ge α k hα0 hα)
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 128 * Lam α k * k / (1 - 2 * α) ^ 2 * ell α k from
      mul_nonneg (div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg k)) (by positivity)) hl0)
    have h2 : 128 * Lam α k * k / (1 - 2 * α) ^ 2 * ell α k
        ≤ 128 * (80 * (1 + α * k)) * k / (1 - 2 * α) ^ 2 * (6 * l') :=
      mul_le_mul (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg k)) (by positivity)) hell hl0
        (by positivity)
    have h3 : 128 * (80 * (1 + α * k)) * k / (1 - 2 * α) ^ 2 * (6 * l') = 61440 * P := by
      rw [hP]; ring
    have h4 : (mB k α : ℝ) < 128 * Lam α k * k / (1 - 2 * α) ^ 2 * ell α k + 1 := by unfold mB; exact h1
    linarith
  have hMB : (MB α ε : ℝ) ≤ 61 * P * u := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 60 / ((1 - 2 * α) * Real.sqrt ε) by positivity)
    have h2 : 60 / ((1 - 2 * α) * Real.sqrt ε) = 60 * (1 / (1 - 2 * α)) * u := by rw [hud]; field_simp
    have h3 : 1 / (1 - 2 * α) ≤ P := by
      have h4 : 1 / (1 - 2 * α) ≤ 1 / (1 - 2 * α) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h5 : 1 / (1 - 2 * α) ^ 2 ≤ k * (1 + α * k) / (1 - 2 * α) ^ 2 :=
        div_le_div_of_nonneg_right (one_le_mul_of_one_le_of_one_le hkr (by linarith)) (by positivity)
      have h6 : k * (1 + α * k) / (1 - 2 * α) ^ 2 ≤ P :=
        le_mul_of_one_le_right (by positivity) hl'1
      exact h4.trans (h5.trans h6)
    have h7 : 1 ≤ P * u := one_le_mul_of_one_le_of_one_le hP1 hu
    have h8 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ 60 by norm_num)) hu0
    have h9 : (MB α ε : ℝ) < 60 / ((1 - 2 * α) * Real.sqrt ε) + 1 := by unfold MB; exact h1
    nlinarith
  have hPB : ((25 * (2 * MB α ε + 1) + 4 * mB k α * ⌈c / Real.sqrt (7 * ε / 8)⌉₊ : ℕ) : ℝ)
      ≤ 493000 * (1 + c) * T1 k α ε := by
    push_cast
    rw [hT1]
    have hPu : 1 ≤ P * u := one_le_mul_of_one_le_of_one_le hP1 hu
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ 4 by norm_num)) hsB
      (Nat.cast_nonneg _) (by positivity)
    have h2 : 0 ≤ P * u := by linarith
    nlinarith [mul_nonneg hc h2]
  have hT10 : 0 ≤ T1 k α ε := by
    rw [hT1]; exact mul_nonneg (by linarith) hu0
  have hT20 : 0 ≤ T2 k ε := by
    rw [hT2]
    have : 0 ≤ lk := by linarith
    positivity
  unfold rawCost
  rw [Nat.cast_add]
  nlinarith [mul_nonneg hc hT10, mul_nonneg hc hT20]

/-- **Theorem 1.** Tolerant Fourier dimensionality testing with query bound
`O(k(1+αk) ln(e(1+αk)/x)/(x²√ε) + k ln(k+1)/√ε)`, `x = 1 − 2α`: there is a program, depending only on
`n, k, α, ε`, which for every `f : F₂ⁿ → {−1, 1}` and all answer laws meeting the specifications accepts a
yes instance and rejects a no instance with probability at least `2/3`, and on every run uses at most
`500000 (1 + c) (T₁ + T₂)` queries, where `c` is the constant of one capped search run. -/
theorem tolerant_tester (n k : ℕ) (α ε c : ℝ) (hk : 1 ≤ k) (hα0 : 0 ≤ α) (hα : α < 1 / 2) (hε : 0 < ε)
    (hε2 : ε < 1 / 2) (hc : 0 ≤ c) :
    ∃ (P : Prog (Qry n) (Ans n) Bool) (N : ℕ),
      CostLE (qcost c) P N ∧ (N : ℝ) ≤ 500000 * (1 + c) *
        (k * (1 + α * k) / ((1 - 2 * α) ^ 2 * Real.sqrt ε)
            * Real.log (Real.exp 1 * (1 + α * k) / (1 - 2 * α))
          + k * Real.log (k + 1) / Real.sqrt ε) ∧
      ∀ (f : V n → ℝ), IsSign f → ∀ ans : (q : Qry n) → PMF (Ans n q), AESpec f ans → SearchSpec f ans →
        (YesInst f k α ε → ENNReal.ofReal (2 / 3) ≤ ((P.eval ans (qcost c)).map Prod.fst).toOuterMeasure {true}) ∧
        (NoInst f k ε → ENNReal.ofReal (2 / 3) ≤ ((P.eval ans (qcost c)).map Prod.fst).toOuterMeasure {false}) := by
  refine ⟨tester n k α ε, rawCost c k α ε, cost_tester c n k α ε,
    rawCost_le c hc k α ε hk hα0 hα hε hε2, fun f hf ans hAE hS => ?_⟩
  rw [out_eq_eval]
  exact tester_correct n k α ε hk hα0 hα hε f hf ans hAE hS

/-- Theorem 1 for `α ≤ 1/k`: the query bound is `O(k ln(e(k+1)/x)/(x²√ε))`. -/
theorem cost_small_alpha (c : ℝ) (hc : 0 ≤ c) (k : ℕ) (α ε : ℝ) (hk : 1 ≤ k) (hα0 : 0 ≤ α)
    (hα : α < 1 / 2) (hε : 0 < ε) (hε2 : ε < 1 / 2) (hak : α * k ≤ 1) :
    (rawCost c k α ε : ℝ) ≤ 1500000 * (1 + c) *
      (k * Real.log (Real.exp 1 * (k + 1) / (1 - 2 * α)) / ((1 - 2 * α) ^ 2 * Real.sqrt ε)) := by
  have hx : 0 < 1 - 2 * α := by linarith
  have hx1 : 1 - 2 * α ≤ 1 := by linarith
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hak0 : 0 ≤ α * k := mul_nonneg hα0 (Nat.cast_nonneg k)
  have hsε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  set L := Real.log (Real.exp 1 * (k + 1) / (1 - 2 * α)) with hL
  set D := (1 - 2 * α) ^ 2 * Real.sqrt ε with hD
  have hD0 : 0 < D := by positivity
  have hDs : D ≤ Real.sqrt ε := mul_le_of_le_one_left hsε.le (pow_le_one₀ hx.le hx1)
  have h1 : Real.log (Real.exp 1 * (1 + α * k) / (1 - 2 * α)) ≤ L := by
    refine Real.log_le_log (by positivity) (div_le_div_of_nonneg_right ?_ hx.le)
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos 1).le
  have h10 : 0 ≤ Real.log (Real.exp 1 * (1 + α * k) / (1 - 2 * α)) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hx, one_mul]
    have := Real.add_one_le_exp (1 : ℝ)
    nlinarith [mul_nonneg (Real.exp_pos 1).le hak0]
  have h2 : Real.log (k + 1) ≤ L := by
    refine Real.log_le_log (by positivity) ?_
    rw [le_div_iff₀ hx]
    have := Real.add_one_le_exp (1 : ℝ)
    nlinarith
  have h20 : 0 ≤ Real.log (k + 1) := Real.log_nonneg (by linarith)
  have hT1 : T1 k α ε ≤ 2 * (k * L / D) := by
    unfold T1
    rw [← hD, div_mul_eq_mul_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hD0.le
    have := mul_le_mul (mul_le_mul_of_nonneg_left (show 1 + α * k ≤ 2 by linarith)
      (Nat.cast_nonneg k)) h1 h10 (by positivity)
    linarith
  have hT2 : T2 k ε ≤ k * L / D := by
    unfold T2
    have h3 : 0 ≤ (k : ℝ) * Real.log (k + 1) := mul_nonneg (Nat.cast_nonneg k) h20
    exact (div_le_div_of_nonneg_left h3 hD0 hDs).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)) hD0.le)
  refine (rawCost_le c hc k α ε hk hα0 hα hε hε2).trans ?_
  have h4 := mul_le_mul_of_nonneg_left (add_le_add hT1 hT2) (show 0 ≤ 500000 * (1 + c) by positivity)
  exact h4.trans_eq (by ring)

/-- Theorem 1 for `α ≤ 1/k` and `k ≥ 3`: the query bound is `O(k ln(k+1)/√ε)`. -/
theorem cost_small_alpha_three (c : ℝ) (hc : 0 ≤ c) (k : ℕ) (α ε : ℝ) (hk : 3 ≤ k) (hα0 : 0 ≤ α)
    (hε : 0 < ε) (hε2 : ε < 1 / 2) (hak : α * k ≤ 1) :
    (rawCost c k α ε : ℝ) ≤ 40500000 * (1 + c) * (k * Real.log (k + 1) / Real.sqrt ε) := by
  have hkr : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have ha3 : α ≤ 1 / 3 := by
    nlinarith [mul_le_mul_of_nonneg_left hkr hα0]
  have hα : α < 1 / 2 := by linarith
  have hx : 1 / 3 ≤ 1 - 2 * α := by linarith
  have hx0 : 0 < 1 - 2 * α := by linarith
  have hsε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hlk : 13 / 10 ≤ Real.log (k + 1) := by
    have h4 : Real.log 4 ≤ Real.log (k + 1) := Real.log_le_log (by norm_num) (by linarith)
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  set L := Real.log (Real.exp 1 * (k + 1) / (1 - 2 * α)) with hL
  have h1 : L ≤ 3 * Real.log (k + 1) := by
    have h2 : L ≤ Real.log (Real.exp 1 * (k + 1) * 3) := by
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_iff₀ hx0]
      have h5 : 0 ≤ Real.exp 1 * (k + 1) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hx h5]
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_mul (Real.exp_pos 1).ne' (by positivity),
      Real.log_exp] at h2
    have h6 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    linarith
  have h3 : k * L / ((1 - 2 * α) ^ 2 * Real.sqrt ε) ≤ 27 * (k * Real.log (k + 1) / Real.sqrt ε) := by
    have h4 : (1 / 9 : ℝ) ≤ (1 - 2 * α) ^ 2 := by nlinarith
    have h5 : 0 ≤ (k : ℝ) * Real.log (k + 1) := mul_nonneg (Nat.cast_nonneg k) (by linarith)
    have h6 : (k : ℝ) * L ≤ 3 * (k * Real.log (k + 1)) := by
      nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) k)]
    calc k * L / ((1 - 2 * α) ^ 2 * Real.sqrt ε)
        ≤ 3 * (k * Real.log (k + 1)) / (1 / 9 * Real.sqrt ε) :=
          div_le_div₀ (by positivity) h6 (by positivity) (mul_le_mul_of_nonneg_right h4 hsε.le)
      _ = 27 * (k * Real.log (k + 1) / Real.sqrt ε) := by ring
  refine (cost_small_alpha c hc k α ε (by omega) hα0 hα hε hε2 hak).trans ?_
  have h7 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1500000 * (1 + c) by positivity)
  exact h7.trans_eq (by ring)

end FourierDim
