import FourierDim.Model

/-!
# Probability bounds for repeated queries

Output laws of programs, the median of independent runs, the capped search for `m` samples, and tail bounds
for independent samples from a distribution on a finite set.
-/

namespace FourierDim

open scoped ENNReal
open QueryModel QueryModel.Prog

variable {n : ℕ}

/-! ## Output laws -/

/-- The law of the output of a program. -/
noncomputable def out {α : Type} (ans : (q : Qry n) → PMF (Ans n q)) (p : Prog (Qry n) (Ans n) α) : PMF α :=
  (p.eval ans (fun _ => 0)).map Prod.fst

lemma out_eq_eval {α : Type} (ans : (q : Qry n) → PMF (Ans n q)) (cost : Qry n → ℕ)
    (p : Prog (Qry n) (Ans n) α) : (p.eval ans cost).map Prod.fst = out ans p := by
  unfold out
  induction p with
  | pure a => simp [eval, PMF.pure_map]
  | query q k ih =>
    simp only [eval, PMF.map_bind, PMF.map_comp]
    exact congrArg _ (funext fun r => ih r)

variable (ans : (q : Qry n) → PMF (Ans n q))

lemma out_pure {α : Type} (a : α) : out ans (.pure a) = PMF.pure a := by
  simp [out, eval, PMF.pure_map]

lemma out_query {α : Type} (q : Qry n) (k : Ans n q → Prog (Qry n) (Ans n) α) :
    out ans (.query q k) = (ans q).bind fun r => out ans (k r) := by
  simp only [out, eval, PMF.map_bind, PMF.map_comp]
  rfl

lemma out_bind {α β : Type} (p : Prog (Qry n) (Ans n) α) (f : α → Prog (Qry n) (Ans n) β) :
    out ans (p.bind f) = (out ans p).bind fun a => out ans (f a) := by
  induction p with
  | pure a => simp [Prog.bind, out_pure]
  | query q k ih =>
    simp only [Prog.bind, out_query, PMF.bind_bind]
    exact congrArg _ (funext fun r => ih r)

/-! ## Expectations and tail events -/

lemma tsum_bind_mul {α β : Type*} (P : PMF α) (F : α → PMF β) (g : β → ℝ≥0∞) :
    ∑' b, P.bind F b * g b = ∑' a, P a * ∑' b, F a b * g b := by
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

lemma tsum_pure_mul {α : Type*} (a : α) (g : α → ℝ≥0∞) : ∑' b, PMF.pure a b * g b = g a := by
  rw [tsum_eq_single a]
  · simp
  · intro b hb; simp [PMF.pure_apply, hb]

/-- A bad event after a first stage: the first stage fails, or the second fails after a good first stage. -/
lemma bind_le {α β : Type*} (P : PMF α) (F : α → PMF β) (E : Set β) (Bad : Set α) (c d : ℝ≥0∞)
    (hP : P.toOuterMeasure Bad ≤ c) (hF : ∀ a ∈ P.support, a ∉ Bad → (F a).toOuterMeasure E ≤ d) :
    (P.bind F).toOuterMeasure E ≤ c + d := by
  classical
  rw [PMF.toOuterMeasure_bind_apply]
  calc ∑' a, P a * (F a).toOuterMeasure E
      ≤ ∑' a, (Bad.indicator P a + P a * d) := by
        refine ENNReal.tsum_le_tsum fun a => ?_
        by_cases ha : a ∈ Bad
        · have : (F a).toOuterMeasure E ≤ 1 := by
            calc (F a).toOuterMeasure E ≤ (F a).toOuterMeasure Set.univ :=
                  (F a).toOuterMeasure.mono (Set.subset_univ _)
              _ = 1 := (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)
          rw [Set.indicator_of_mem ha]
          exact le_add_right (by simpa using mul_le_mul' le_rfl this)
        · rw [Set.indicator_of_notMem ha, zero_add]
          by_cases h0 : a ∈ P.support
          · exact mul_le_mul' le_rfl (hF a h0 ha)
          · simp [(PMF.apply_eq_zero_iff _ _).2 h0]
    _ = P.toOuterMeasure Bad + d := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, PMF.toOuterMeasure_apply]
    _ ≤ c + d := by gcongr

/-! ## Independent runs of one query -/

/-- The law of the answers of `N` runs. -/
noncomputable def iidL (q : Qry n) (N : ℕ) : PMF (List (Ans n q)) := out ans (reps q N)

lemma iid_expect (q : Qry n) (w : Ans n q → ℝ≥0∞) (N : ℕ) :
    ∑' l, iidL ans q N l * (l.map w).prod = (∑' r, ans q r * w r) ^ N := by
  unfold iidL
  induction N with
  | zero => simp [reps, out_pure, tsum_pure_mul]
  | succ N ih =>
    simp only [reps, out_query, out_bind, out_pure, tsum_bind_mul, tsum_pure_mul, List.map_cons,
      List.prod_cons]
    simp_rw [mul_left_comm (out ans (reps q N) _), ENNReal.tsum_mul_left, ih]
    rw [pow_succ', ← ENNReal.tsum_mul_right]
    simp_rw [mul_assoc]

lemma iid_length (q : Qry n) (N : ℕ) : ∀ l ∈ (iidL ans q N).support, l.length = N := by
  unfold iidL
  induction N with
  | zero => simp [reps, out_pure]
  | succ N ih =>
    intro l hl
    simp only [reps, out_query, out_bind, out_pure, PMF.mem_support_bind_iff, PMF.support_pure,
      Set.mem_singleton_iff] at hl
    obtain ⟨r, -, t, ht, rfl⟩ := hl
    simp [ih t ht]

/-- If one run is bad with probability at most `1/5`, then at least half of `N` runs are bad with probability
at most `(4/5)^N`. -/
lemma half_bad (q : Qry n) (bad : Ans n q → Bool) (N : ℕ)
    (h : (ans q).toOuterMeasure {r | bad r = true} ≤ ENNReal.ofReal (1 / 5)) :
    (iidL ans q N).toOuterMeasure {l | N ≤ 2 * l.countP bad} ≤ ENNReal.ofReal ((4 / 5) ^ N) := by
  classical
  set w : Ans n q → ℝ≥0∞ := fun r => if bad r then 4 else 1 with hw
  have h5 : ENNReal.ofReal (1 / 5) = 5⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  have hE : ∑' r, ans q r * w r ≤ ENNReal.ofReal (8 / 5) := by
    have e : ∑' r, ans q r * w r = 1 + 3 * (ans q).toOuterMeasure {r | bad r = true} := by
      rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left, ← (ans q).tsum_coe, ← ENNReal.tsum_add]
      refine tsum_congr fun r => ?_
      by_cases c : bad r
      · simp only [hw, c, if_true, Set.indicator_of_mem (show r ∈ {r | bad r = true} from c)]
        ring
      · rw [Set.indicator_of_notMem (show r ∉ {r | bad r = true} from c)]
        simp [hw, c]
    rw [e]
    calc 1 + 3 * (ans q).toOuterMeasure {r | bad r = true} ≤ 1 + 3 * ENNReal.ofReal (1 / 5) := by
          gcongr
      _ = ENNReal.ofReal (8 / 5) := by
          rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
  have hprod : ∀ l : List (Ans n q), (l.map w).prod = 4 ^ l.countP bad := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.map_cons, List.prod_cons, ih, List.countP_cons]
      by_cases c : bad a = true
      · simp only [hw, if_pos c, pow_succ']
      · simp only [hw, if_neg c, one_mul, add_zero]
  have hM : (iidL ans q N).toOuterMeasure {l | N ≤ 2 * l.countP bad} * 2 ^ N
      ≤ ENNReal.ofReal (8 / 5) ^ N := by
    calc _ ≤ ∑' l, iidL ans q N l * (l.map w).prod := by
          rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
          refine ENNReal.tsum_le_tsum fun l => ?_
          by_cases c : N ≤ 2 * l.countP bad
          · rw [Set.indicator_of_mem (show l ∈ {l | N ≤ 2 * l.countP bad} from c), hprod]
            refine mul_le_mul' le_rfl ?_
            calc (2 : ℝ≥0∞) ^ N ≤ 2 ^ (2 * l.countP bad) := pow_le_pow_right₀ (by norm_num) c
              _ = 4 ^ l.countP bad := by rw [pow_mul]; norm_num
          · rw [Set.indicator_of_notMem (show l ∉ {l | N ≤ 2 * l.countP bad} from c)]
            simp
      _ = (∑' r, ans q r * w r) ^ N := iid_expect ans q w N
      _ ≤ _ := by gcongr
  have h2 : ENNReal.ofReal (8 / 5) ^ N = ENNReal.ofReal ((4 / 5) ^ N) * 2 ^ N := by
    rw [ENNReal.ofReal_pow (by norm_num), ← mul_pow,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [h2] at hM
  exact (ENNReal.mul_le_mul_iff_left (by positivity) (by finiteness)).mp hM

/-! ## The median -/

lemma med_mem (l : List ℝ) (a b : ℝ)
    (h : l.length < 2 * l.countP fun v => decide (a ≤ v ∧ v ≤ b)) : a ≤ med l ∧ med l ≤ b := by
  set good := l.toFinset.filter fun v => a ≤ v ∧ v ≤ b with hgood
  set C := l.toFinset.filter fun v => l.length < 2 * l.countP fun u => decide (u ≤ v) with hC
  have hne : good.Nonempty := by
    have : 0 < l.countP fun v => decide (a ≤ v ∧ v ≤ b) := by omega
    obtain ⟨v, hv, hp⟩ := List.countP_pos_iff.mp this
    exact ⟨v, by simpa [hgood] using ⟨hv, of_decide_eq_true hp⟩⟩
  set g := good.max' hne with hg
  have hgm := Finset.mem_filter.mp (good.max'_mem hne)
  have hgC : g ∈ C := by
    refine Finset.mem_filter.mpr ⟨hgm.1, lt_of_lt_of_le h (Nat.mul_le_mul_left _ ?_)⟩
    refine List.countP_mono_left fun v hv hp => ?_
    have : v ∈ good := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv, of_decide_eq_true hp⟩
    exact decide_eq_true (good.le_max' v this)
  have hCne : C.Nonempty := ⟨g, hgC⟩
  have hmed : med l = C.min' hCne := dif_pos hCne
  rw [hmed]
  refine ⟨?_, (C.min'_le g hgC).trans hgm.2.2⟩
  have hm := Finset.mem_filter.mp (C.min'_mem hCne)
  by_contra hlt
  push Not at hlt
  have hsum : l.countP (fun u => decide (u ≤ C.min' hCne))
      + l.countP (fun v => decide (a ≤ v ∧ v ≤ b)) ≤ l.length := by
    have key : ∀ t : List ℝ, t.countP (fun u => decide (u ≤ C.min' hCne))
        + t.countP (fun v => decide (a ≤ v ∧ v ≤ b)) ≤ t.length := by
      intro t
      induction t with
      | nil => simp
      | cons x t ih =>
        have : ¬ (x ≤ C.min' hCne ∧ (a ≤ x ∧ x ≤ b)) := fun hx => by linarith [hx.1, hx.2.1]
        simp only [List.countP_cons, List.length_cons, decide_eq_true_eq]
        split_ifs with h1 h2 <;> first | omega | exact absurd ⟨h1, h2⟩ this
    exact key l
  have := hm.2
  omega

/-! ## The capped search -/

/-- One search run returns a sample with law `ν` with probability `r`. -/
def Draws (S : List (V n)) (p r : ℝ) (ν : V n → ℝ) : Prop :=
  (∀ s, ans (.samp S p) (some s) = ENNReal.ofReal (r * ν s)) ∧ ans (.samp S p) none = ENNReal.ofReal (1 - r)

/-- Probability of an event for `m` independent samples from `ν`. -/
noncomputable def iidPr {β : Type*} [Fintype β] (ν : β → ℝ) (m : ℕ) (E : Set (Fin m → β)) : ℝ :=
  ∑ f : Fin m → β, E.indicator (fun f => ∏ i, ν (f i)) f

lemma iidPr_nonneg {β : Type*} [Fintype β] {ν : β → ℝ} (hν : ∀ b, 0 ≤ ν b) (m : ℕ)
    (E : Set (Fin m → β)) : 0 ≤ iidPr ν m E :=
  Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => Finset.prod_nonneg fun _ _ => hν _) _

lemma iidPr_succ {β : Type*} [Fintype β] (ν : β → ℝ) (m : ℕ) (E : Set (Fin (m + 1) → β)) :
    iidPr ν (m + 1) E = ∑ b, ν b * iidPr ν m {f | Fin.cons b f ∈ E} := by
  classical
  unfold iidPr
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (m + 1) => β)
    (fun x => E.indicator (fun f => ∏ i, ν (f i)) (Fin.cons x.1 x.2))
    (fun f => E.indicator (fun f => ∏ i, ν (f i)) f) (fun _ => by simp [Fin.consEquiv]),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Set.indicator_apply, Set.mem_setOf_eq, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    mul_ite, mul_zero]

/-- The bad outcomes of the search: not enough samples, or a sample tuple in `E`. -/
def badSet {β : Type*} (m : ℕ) (E : Set (Fin m → β)) : Set (Option (List β)) :=
  {o | ∀ f : Fin m → β, o = some (List.ofFn f) → f ∈ E}

lemma collect_bad (S : List (V n)) (p r : ℝ) (ν : V n → ℝ) (hd : Draws ans S p r ν) (hr : 1 / 2 ≤ r)
    (hr1 : r ≤ 1) (hν : ∀ s, 0 ≤ ν s) (hν1 : ∑ s, ν s = 1) (N m : ℕ) (E : Set (Fin m → V n)) :
    (out ans (collect S p N m)).toOuterMeasure (badSet m E)
      ≤ ENNReal.ofReal ((3 / 4) ^ N * 2 ^ m + iidPr ν m E) := by
  classical
  have hP := iidPr_nonneg hν
  have hle1 : ∀ (P : PMF (Option (List (V n)))) (T : Set (Option (List (V n)))),
      P.toOuterMeasure T ≤ 1 := fun P T =>
    calc P.toOuterMeasure T ≤ P.toOuterMeasure Set.univ := P.toOuterMeasure.mono (Set.subset_univ _)
      _ = 1 := (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)
  induction N generalizing m with
  | zero =>
    cases m with
    | zero =>
      have : collect S p 0 0 = (.pure (some []) : Prog (Qry n) (Ans n) _) := rfl
      rw [this, out_pure, PMF.toOuterMeasure_pure_apply]
      split_ifs with h
      · have hf : (Fin.elim0 : Fin 0 → V n) ∈ E := h _ (by simp)
        refine ENNReal.one_le_ofReal.mpr ?_
        have : iidPr ν 0 E = 1 := by
          unfold iidPr
          rw [Fintype.sum_unique, Set.indicator_of_mem]
          · simp
          · convert hf
        rw [this]; norm_num
      · exact zero_le
    | succ m =>
      refine (hle1 _ _).trans (ENNReal.one_le_ofReal.mpr ?_)
      have : (1 : ℝ) ≤ 2 ^ (m + 1) := one_le_pow₀ (by norm_num)
      have := hP (m + 1) E
      simp only [pow_zero, one_mul]
      linarith
  | succ N ih =>
    cases m with
    | zero =>
      have : collect S p (N + 1) 0 = (.pure (some []) : Prog (Qry n) (Ans n) _) := rfl
      rw [this, out_pure, PMF.toOuterMeasure_pure_apply]
      split_ifs with h
      · have hf : (Fin.elim0 : Fin 0 → V n) ∈ E := h _ (by simp)
        refine ENNReal.one_le_ofReal.mpr ?_
        have : iidPr ν 0 E = 1 := by
          unfold iidPr
          rw [Fintype.sum_unique, Set.indicator_of_mem]
          · simp
          · convert hf
        rw [this]
        have : (0 : ℝ) ≤ (3 / 4) ^ (N + 1) * 2 ^ 0 := by positivity
        linarith
      · exact zero_le
    | succ m =>
      set A : ℝ := (3 / 4) ^ N * 2 ^ m with hA
      have hA0 : 0 ≤ A := by positivity
      have e1 : (3 / 4 : ℝ) ^ N * 2 ^ (m + 1) = 2 * A := by rw [hA, pow_succ]; ring
      have e2 : (3 / 4 : ℝ) ^ (N + 1) * 2 ^ (m + 1) = 3 / 2 * A := by rw [hA, pow_succ, pow_succ]; ring
      set Pm := iidPr ν (m + 1) E with hPm
      have hPm0 : 0 ≤ Pm := hP _ _
      rw [collect, out_query, PMF.toOuterMeasure_bind_apply]
      rw [tsum_fintype (L := .unconditional _), Fintype.sum_option]
      have hnone : (ans (.samp S p) none) * (out ans (collect S p N (m + 1))).toOuterMeasure
          (badSet (m + 1) E) ≤ ENNReal.ofReal ((1 - r) * (2 * A + Pm)) := by
        rw [hd.2, ENNReal.ofReal_mul (by linarith)]
        refine mul_le_mul' le_rfl ?_
        rw [← e1]; exact ih (m + 1) E
      have hsome : ∀ s : V n, (ans (.samp S p) (some s)) *
          (out ans ((collect S p N m).bind fun o => .pure (o.map (s :: ·)))).toOuterMeasure
            (badSet (m + 1) E)
          ≤ ENNReal.ofReal (r * ν s * (A + iidPr ν m {f | Fin.cons s f ∈ E})) := by
        intro s
        rw [hd.1 s, ENNReal.ofReal_mul (mul_nonneg (by linarith) (hν s))]
        refine mul_le_mul' le_rfl ?_
        have : (out ans ((collect S p N m).bind fun o => .pure (o.map (s :: ·))))
            = (out ans (collect S p N m)).map (Option.map (s :: ·)) := by
          rw [out_bind]
          simp only [out_pure]
          rfl
        rw [this, PMF.toOuterMeasure_map_apply]
        have hsub : Option.map (s :: ·) ⁻¹' badSet (m + 1) E ⊆ badSet m {f | Fin.cons s f ∈ E} := by
          intro o ho f hf
          have h' : Option.map (s :: ·) o = some (List.ofFn (Fin.cons s f : Fin (m + 1) → V n)) := by
            rw [hf, Option.map_some, List.ofFn_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
          exact ho (Fin.cons s f) h'
        exact le_trans (MeasureTheory.measure_mono hsub) (ih m {f | Fin.cons s f ∈ E})
      refine (add_le_add hnone (Finset.sum_le_sum fun s _ => hsome s)).trans ?_
      have hsum0 : ∀ s ∈ Finset.univ, 0 ≤ r * ν s * (A + iidPr ν m {f | Fin.cons s f ∈ E}) :=
        fun s _ => mul_nonneg (mul_nonneg (by linarith) (hν s)) (add_nonneg hA0 (hP _ _))
      rw [← ENNReal.ofReal_sum_of_nonneg hsum0, ← ENNReal.ofReal_add
        (mul_nonneg (by linarith) (by linarith)) (Finset.sum_nonneg hsum0)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : ∑ s, r * ν s * (A + iidPr ν m {f | Fin.cons s f ∈ E}) = r * (A + Pm) := by
        rw [hPm, iidPr_succ]
        simp only [mul_add, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul,
          hν1, one_mul]
      rw [this, e2]
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) hA0]

/-! ## Tail bounds for independent samples -/

open Classical in
/-- Number of the samples satisfying `P`. -/
noncomputable def cnt {β : Type*} {m : ℕ} (P : β → Prop) (f : Fin m → β) (I : Finset (Fin m)) : ℕ :=
  (I.filter fun i => P (f i)).card

/-- Second-moment bound: `Pr[X > τ] ≤ m p / (τ − m p)²` for a binomial `X` whose success probability is at
most `p`. -/
lemma second_moment_tail {β : Type*} [Fintype β] (ν : β → ℝ) (hν : ∀ b, 0 ≤ ν b) (hν1 : ∑ b, ν b = 1)
    (P : β → Prop) [DecidablePred P] (m : ℕ) (τ p : ℝ) (hp : ∑ b, (if P b then ν b else 0) ≤ p)
    (hτ : m * p < τ) :
    iidPr ν m {f | τ < cnt P f Finset.univ} ≤ m * p / (τ - m * p) ^ 2 := by
  classical
  set q := ∑ b, (if P b then ν b else 0) with hq
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun b _ => by split_ifs; exacts [hν b, le_rfl]
  set X : β → ℝ := fun b => (if P b then 1 else 0) - q with hX
  have hX1 : ∑ b, ν b * X b = 0 := by
    simp only [hX, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hν1, one_mul, ← hq, sub_self]
  have hX2 : ∑ b, ν b * X b ^ 2 = q * (1 - q) := by
    have : ∀ b, ν b * X b ^ 2 = (1 - 2 * q) * (if P b then ν b else 0) + q ^ 2 * ν b := by
      intro b; simp only [hX]; split_ifs <;> ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hν1, ← hq]; ring
  have split : ∀ (m : ℕ) (G : (Fin (m + 1) → β) → ℝ),
      ∑ f, G f = ∑ b, ∑ g : Fin m → β, G (Fin.cons b g) := by
    intro m G
    rw [← Fintype.sum_prod_type' (f := fun b g => G (Fin.cons b g))]
    exact (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (m + 1) => β)
      (fun x => G (Fin.cons x.1 x.2)) G (fun _ => by simp [Fin.consEquiv])).symm
  have h0 : ∀ m : ℕ, ∑ f : Fin m → β, ∏ i, ν (f i) = 1 := by
    intro m
    rw [← Fintype.prod_sum (fun (_ : Fin m) b => ν b)]
    simp [hν1]
  have expand : ∀ (m : ℕ) (b : β) (g : Fin m → β),
      (∏ i, ν ((Fin.cons b g : Fin (m + 1) → β) i)) = ν b * ∏ i, ν (g i) := by
    intro m b g
    simp [Fin.prod_univ_succ]
  have expandS : ∀ (m : ℕ) (b : β) (g : Fin m → β),
      (∑ i, X ((Fin.cons b g : Fin (m + 1) → β) i)) = X b + ∑ i, X (g i) := by
    intro m b g
    simp [Fin.sum_univ_succ]
  have h1 : ∀ m : ℕ, ∑ f : Fin m → β, (∏ i, ν (f i)) * (∑ i, X (f i)) = 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [split]
      have : ∀ b, ∑ g : Fin m → β, (∏ i, ν ((Fin.cons b g : Fin (m + 1) → β) i))
          * (∑ i, X ((Fin.cons b g : Fin (m + 1) → β) i)) = ν b * X b := by
        intro b
        simp only [expand, expandS]
        have e : ∀ g : Fin m → β, ν b * (∏ i, ν (g i)) * (X b + ∑ i, X (g i))
            = ν b * X b * (∏ i, ν (g i)) + ν b * ((∏ i, ν (g i)) * ∑ i, X (g i)) := fun g => by ring
        simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, h0, ih, mul_zero, add_zero, mul_one]
      simp only [this, hX1]
  have h2 : ∀ m : ℕ, ∑ f : Fin m → β, (∏ i, ν (f i)) * (∑ i, X (f i)) ^ 2 = m * (q * (1 - q)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [split]
      have : ∀ b, ∑ g : Fin m → β, (∏ i, ν ((Fin.cons b g : Fin (m + 1) → β) i))
          * (∑ i, X ((Fin.cons b g : Fin (m + 1) → β) i)) ^ 2
            = ν b * X b ^ 2 + ν b * (m * (q * (1 - q))) := by
        intro b
        simp only [expand, expandS]
        have e : ∀ g : Fin m → β, ν b * (∏ i, ν (g i)) * (X b + ∑ i, X (g i)) ^ 2
            = ν b * X b ^ 2 * (∏ i, ν (g i)) + 2 * ν b * X b * ((∏ i, ν (g i)) * ∑ i, X (g i))
              + ν b * ((∏ i, ν (g i)) * (∑ i, X (g i)) ^ 2) := fun g => by ring
        simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, h0, h1, ih, mul_zero, add_zero,
          mul_one]
      simp only [this, Finset.sum_add_distrib, ← Finset.sum_mul, hX2, hν1]
      push_cast; ring
  have hqp : q ≤ p := hp
  have hmq : (m : ℝ) * q ≤ m * p := mul_le_mul_of_nonneg_left hqp (Nat.cast_nonneg m)
  have hd : 0 < τ - m * p := by linarith
  have key : iidPr ν m {f | τ < cnt P f Finset.univ}
      ≤ ∑ f : Fin m → β, (∏ i, ν (f i)) * (∑ i, X (f i)) ^ 2 / (τ - m * p) ^ 2 := by
    refine Finset.sum_le_sum fun f _ => ?_
    have hw : 0 ≤ ∏ i, ν (f i) := Finset.prod_nonneg fun _ _ => hν _
    by_cases c : f ∈ {f : Fin m → β | τ < cnt P f Finset.univ}
    · rw [Set.indicator_of_mem c, le_div_iff₀ (by positivity)]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le ?_ 2) hw
      have : ∑ i, X (f i) = cnt P f Finset.univ - m * q := by
        have e : ∑ i : Fin m, (if P (f i) then (1 : ℝ) else 0) = cnt P f Finset.univ := by
          unfold cnt
          rw [Finset.card_filter]
          push_cast
          exact Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl
        simp only [hX, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, e]
      rw [this]
      have c' : τ < cnt P f Finset.univ := c
      linarith
    · rw [Set.indicator_of_notMem c]
      positivity
  rw [← Finset.sum_div, h2] at key
  refine key.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
  nlinarith

/-- Lower tail with a target set that depends only on the samples in `J`: if every sample misses the target
with probability at least `p` and at most `τ` samples outside `J` miss it, this has probability at most
`e^{θτ} (1 − (1 − e^{−θ}) p)^{m − |J|}`. -/
lemma lower_tail {β : Type*} [Fintype β] (ν : β → ℝ) (hν : ∀ b, 0 ≤ ν b) (hν1 : ∑ b, ν b = 1)
    (m : ℕ) (J : Finset (Fin m)) (T : (Fin m → β) → β → Prop) [∀ f, DecidablePred (T f)]
    (hT : ∀ f g : Fin m → β, (∀ i ∈ J, f i = g i) → ∀ b, T f b ↔ T g b)
    (τ θ p : ℝ) (hθ : 0 ≤ θ) (hp1 : p ≤ 1) :
    iidPr ν m {f | p ≤ ∑ b, (if T f b then 0 else ν b) ∧ (cnt (fun b => ¬ T f b) f Jᶜ : ℝ) ≤ τ}
      ≤ Real.exp (θ * τ) * (1 - (1 - Real.exp (-θ)) * p) ^ (m - J.card) := by
  classical
  have hne : Nonempty β := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hν1
  obtain ⟨b0⟩ := hne
  set e := Equiv.piEquivPiSubtypeProd (fun i : Fin m => i ∈ J) (fun _ => β) with he
  set h0 : {i : Fin m // i ∉ J} → β := fun _ => b0 with hh0
  set E : Set (Fin m → β) :=
    {f | p ≤ ∑ b, (if T f b then 0 else ν b) ∧ (cnt (fun b => ¬ T f b) f Jᶜ : ℝ) ≤ τ} with hE
  set c : ℝ := 1 - (1 - Real.exp (-θ)) * p with hc
  have hexp : Real.exp (-θ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hc0 : 0 ≤ c := by
    have h1 : (1 - Real.exp (-θ)) * p ≤ (1 - Real.exp (-θ)) * 1 :=
      mul_le_mul_of_nonneg_left hp1 (by linarith)
    have := Real.exp_pos (-θ)
    rw [hc]; linarith
  have hsum : iidPr ν m E = ∑ g, ∑ h, E.indicator (fun f => ∏ i, ν (f i)) (e.symm (g, h)) := by
    unfold iidPr
    rw [← Fintype.sum_prod_type' (f := fun g h => E.indicator (fun f => ∏ i, ν (f i)) (e.symm (g, h)))]
    exact (Fintype.sum_equiv e.symm (fun x => E.indicator (fun f => ∏ i, ν (f i)) (e.symm (x.1, x.2)))
      (fun f => E.indicator (fun f => ∏ i, ν (f i)) f) (fun _ => rfl)).symm
  have hin : ∀ g (h : {i : Fin m // i ∉ J} → β) (i : Fin m) (hi : i ∈ J), e.symm (g, h) i = g ⟨i, hi⟩ := by
    intro g h i hi; simp [he, hi]
  have hout : ∀ g (h : {i : Fin m // i ∉ J} → β) (i : {i : Fin m // i ∉ J}), e.symm (g, h) i.1 = h i := by
    intro g h i; simp [he, i.2]
  have hprod : ∀ g (h : {i : Fin m // i ∉ J} → β),
      ∏ i, ν (e.symm (g, h) i) = (∏ i, ν (g i)) * ∏ i, ν (h i) := by
    intro g h
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ J) (fun i => ν (e.symm (g, h) i))]
    congr 1
    · have : (fun i : {i // i ∈ J} => ν (e.symm (g, h) i.1)) = fun i => ν (g i) :=
        funext fun i => by rw [hin g h i.1 i.2]
      rw [this]
      congr!
    · exact Finset.prod_congr rfl fun i _ => by rw [hout]
  have hcard : Fintype.card {i : Fin m // i ∉ J} = m - J.card := by
    rw [Fintype.card_subtype_compl]; simp
  have hbound : ∀ g, ∑ h, E.indicator (fun f => ∏ i, ν (f i)) (e.symm (g, h))
      ≤ (∏ i, ν (g i)) * (Real.exp (θ * τ) * c ^ (m - J.card)) := by
    intro g
    have hg : 0 ≤ ∏ i, ν (g i) := Finset.prod_nonneg fun _ _ => hν _
    set T0 := T (e.symm (g, h0)) with hT0
    have hTT : ∀ h b, T (e.symm (g, h)) b ↔ T0 b := by
      intro h b
      refine hT _ _ (fun i hi => ?_) b
      rw [hin g h i hi, hin g h0 i hi]
    by_cases hmass : p ≤ ∑ b, (if T0 b then 0 else ν b)
    swap
    · refine le_trans (Finset.sum_nonpos fun h _ => ?_) (by positivity)
      rw [Set.indicator_of_notMem]
      intro hf
      apply hmass
      refine hf.1.trans_eq (Finset.sum_congr rfl fun b _ => ?_)
      exact if_congr (hTT h b) rfl rfl
    set w : β → ℝ := fun b => if T0 b then 1 else Real.exp (-θ) with hw
    have hw0 : ∀ b, 0 ≤ w b := fun b => by
      simp only [hw]; split_ifs
      exacts [zero_le_one, (Real.exp_pos _).le]
    have hstep : ∀ h, E.indicator (fun f => ∏ i, ν (f i)) (e.symm (g, h))
        ≤ (∏ i, ν (g i)) * Real.exp (θ * τ) * ∏ i, ν (h i) * w (h i) := by
      intro h
      have hh : 0 ≤ ∏ i, ν (h i) * w (h i) :=
        Finset.prod_nonneg fun _ _ => mul_nonneg (hν _) (hw0 _)
      by_cases hf : e.symm (g, h) ∈ E
      swap
      · rw [Set.indicator_of_notMem hf]; positivity
      rw [Set.indicator_of_mem hf, hprod, Finset.prod_mul_distrib]
      have hcount : (cnt (fun b => ¬ T (e.symm (g, h)) b) (e.symm (g, h)) Jᶜ : ℝ)
          = ∑ i : {i : Fin m // i ∉ J}, (if T0 (h i) then 0 else 1) := by
        unfold cnt
        rw [Finset.card_filter]
        push_cast
        rw [Finset.sum_subtype (p := fun i => i ∉ J) Jᶜ (fun i => Finset.mem_compl)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hout]
        by_cases hb : T0 (h i)
        · simp [hb, (hTT h _).mpr hb]
        · simp [hb, mt (hTT h _).mp hb]
      have hwprod : ∏ i, w (h i)
          = Real.exp (-θ * ∑ i : {i : Fin m // i ∉ J}, (if T0 (h i) then 0 else 1)) := by
        rw [Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [hw]
        split_ifs <;> simp
      have h1 : 1 ≤ Real.exp (θ * τ) * ∏ i, w (h i) := by
        rw [hwprod, ← Real.exp_add]
        refine Real.one_le_exp ?_
        rw [← hcount]
        have := mul_le_mul_of_nonneg_left hf.2 hθ
        linarith
      have hh' : 0 ≤ ∏ i, ν (h i) := Finset.prod_nonneg fun _ _ => hν _
      calc (∏ i, ν (g i)) * ∏ i, ν (h i)
          = (∏ i, ν (g i)) * (∏ i, ν (h i)) * 1 := by ring
        _ ≤ (∏ i, ν (g i)) * (∏ i, ν (h i)) * (Real.exp (θ * τ) * ∏ i, w (h i)) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hg hh')
        _ = _ := by ring
    refine (Finset.sum_le_sum fun h _ => hstep h).trans ?_
    rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (_ : {i : Fin m // i ∉ J}) b => ν b * w b),
      Finset.prod_const, Finset.card_univ, hcard, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hg (Real.exp_pos _).le)
    refine pow_le_pow_left₀ (Finset.sum_nonneg fun b _ => mul_nonneg (hν b) (hw0 b)) ?_ _
    have : ∑ b, ν b * w b = 1 - (1 - Real.exp (-θ)) * ∑ b, (if T0 b then 0 else ν b) := by
      have e : ∀ b, ν b * w b = ν b - (1 - Real.exp (-θ)) * (if T0 b then 0 else ν b) := by
        intro b
        simp only [hw]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun b _ => e b, Finset.sum_sub_distrib, ← Finset.mul_sum, hν1]
    rw [this, hc]
    have := mul_le_mul_of_nonneg_left hmass (sub_nonneg.mpr hexp)
    linarith
  rw [hsum]
  refine (Finset.sum_le_sum fun g _ => hbound g).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, ← Fintype.prod_sum (fun (_ : {i : Fin m // i ∈ J}) b => ν b)]
  simp [hν1]

lemma exp_neg_le_quad (θ : ℝ) (hθ : 0 ≤ θ) : Real.exp (-θ) ≤ 1 - θ + θ ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hθ
  have h2 : 0 < 1 - θ + θ ^ 2 / 2 := by nlinarith [sq_nonneg (θ - 1)]
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos θ)]
  have h3 := mul_le_mul_of_nonneg_left h1 h2.le
  nlinarith [pow_nonneg hθ 4]

/-- The number of sets of at most `k` among `m` indices is at most `(em/k)^k`. -/
lemma card_small_sets (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    ((Finset.univ.filter fun J : Finset (Fin m) => J.card ≤ k).card : ℝ) ≤ (Real.exp 1 * m / k) ^ k := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le hk hkm)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set r : ℝ := k / m with hr
  have hr0 : 0 < r := div_pos hk0 hm
  have hr1 : r ≤ 1 := (div_le_one hm).mpr (by exact_mod_cast hkm)
  have h1 : ((Finset.univ.filter fun J : Finset (Fin m) => J.card ≤ k).card : ℝ) * r ^ k
      ≤ (r + 1) ^ m := by
    have e : (r + 1) ^ m = ∑ J : Finset (Fin m), r ^ J.card := by
      have := Finset.prod_add (fun _ => r) (fun _ => (1 : ℝ)) (Finset.univ : Finset (Fin m))
      simpa using this
    rw [e, Finset.card_filter]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun J _ => ?_
    split_ifs with h
    · rw [one_mul]; exact pow_le_pow_of_le_one hr0.le hr1 h
    · rw [zero_mul]; positivity
  have h2 : (r + 1) ^ m ≤ Real.exp 1 ^ k := by
    calc (r + 1) ^ m ≤ (Real.exp r) ^ m := by
          exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp r) m
      _ = Real.exp 1 ^ k := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, hr]
          congr 1
          field_simp
  have h3 := h1.trans h2
  rw [← le_div_iff₀ (pow_pos hr0 k)] at h3
  refine h3.trans_eq ?_
  rw [← div_pow, hr]
  congr 1
  field_simp

end FourierDim
