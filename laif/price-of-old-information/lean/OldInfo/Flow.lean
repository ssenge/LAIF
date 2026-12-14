import OldInfo.Price

/-!
# The price of old information: flows over time

The two-link model of Theorem 1 of `laif/price-of-old-information` as flows over time: routers with delayed
information, the point queue of link 1 as a reflected path, the deficit against the optimum, and the loss up to a
horizon. This file holds the path facts for a single realization of a rule.
-/

namespace OldInfo

open Real MeasureTheory Set Filter Topology

noncomputable section

/-! ### The reflected path -/

/-- Running infimum of `X` over `[a, t]` (for `t < a` it is `X a`). -/
def runInf (a : ℝ) (X : ℝ → ℝ) (t : ℝ) : ℝ := ⨅ r : ℝ, X (max a (min r t))

/-- The queue of a point queue that is empty at time `a` and whose inflow minus capacity integrates to `X`. -/
def refl (a : ℝ) (X : ℝ → ℝ) (t : ℝ) : ℝ := X t - min 0 (runInf a X t)

lemma clamp_mem (a t r : ℝ) : max a (min r t) ∈ Icc a (max a t) :=
  ⟨le_max_left _ _, max_le_max le_rfl (min_le_right _ _)⟩

lemma clamp_of_mem {a t s : ℝ} (hs : s ∈ Icc a t) : max a (min s t) = s := by
  rw [min_eq_left hs.2, max_eq_right hs.1]

lemma runInf_bdd {a t : ℝ} {X : ℝ → ℝ} (hX : Continuous X) :
    BddBelow (range fun r : ℝ => X (max a (min r t))) := by
  obtain ⟨b, hb⟩ := (isCompact_Icc.image_of_continuousOn (hX.continuousOn (s := Icc a (max a t)))).bddBelow
  exact ⟨b, by rintro _ ⟨r, rfl⟩; exact hb ⟨_, clamp_mem a t r, rfl⟩⟩

lemma runInf_le {a s t : ℝ} {X : ℝ → ℝ} (hX : Continuous X) (hs : s ∈ Icc a t) : runInf a X t ≤ X s := by
  have := ciInf_le (runInf_bdd (a := a) (t := t) hX) s
  simp only [clamp_of_mem hs] at this
  exact this

lemma le_runInf {a t m : ℝ} {X : ℝ → ℝ} (ht : a ≤ t) (h : ∀ s ∈ Icc a t, m ≤ X s) : m ≤ runInf a X t :=
  le_ciInf fun r => h _ ⟨le_max_left _ _, max_le ht (min_le_right _ _)⟩

lemma runInf_anti {a t t' : ℝ} {X : ℝ → ℝ} (hX : Continuous X) (ht : a ≤ t) (htt : t ≤ t') :
    runInf a X t' ≤ runInf a X t :=
  le_runInf ht fun _ hs => runInf_le hX ⟨hs.1, hs.2.trans htt⟩

lemma refl_ge_sub {a s t : ℝ} {X : ℝ → ℝ} (hX : Continuous X) (hs : s ∈ Icc a t) :
    X t - X s ≤ refl a X t := by
  have := runInf_le hX hs
  unfold refl
  linarith [min_le_right (0:ℝ) (runInf a X t)]

lemma refl_nonneg {a t : ℝ} {X : ℝ → ℝ} (hX : Continuous X) (ht : a ≤ t) : 0 ≤ refl a X t := by
  have := refl_ge_sub hX ⟨ht, le_rfl⟩ (X := X)
  linarith

/-- The queue changes at least as much as the net inflow. -/
lemma refl_sub_ge {a t t' : ℝ} {X : ℝ → ℝ} (hX : Continuous X) (ht : a ≤ t) (htt : t ≤ t') :
    X t' - X t ≤ refl a X t' - refl a X t := by
  have h := min_le_min_left (0:ℝ) (runInf_anti hX ht htt)
  unfold refl
  linarith

lemma runInf_eq_rat {a t : ℝ} {X : ℝ → ℝ} (hX : Continuous X) :
    runInf a X t = ⨅ r : ℚ, X (max a (min (r : ℝ) t)) := by
  have hc : Continuous fun r : ℝ => X (max a (min r t)) :=
    hX.comp (continuous_const.max (continuous_id.min continuous_const))
  exact (Dense.ciInf' (S := range ((↑) : ℚ → ℝ)) Rat.denseRange_cast hc).symm.trans
    (iInf_range' (fun r : ℝ => X (max a (min r t))) ((↑) : ℚ → ℝ))

lemma refl_monotoneOn {a : ℝ} {X : ℝ → ℝ} (hX : Continuous X) :
    MonotoneOn (fun t => -min 0 (runInf a X t)) (Ici a) := fun t ht t' _ htt => by
  simp only [neg_le_neg_iff]
  exact min_le_min_left 0 (runInf_anti hX ht htt)

/-! ### Small or large -/

/-- A nonnegative function that falls at rate at most `K` is eventually small or has large integrals. -/
lemma small_or_large {g : ℝ → ℝ} {b K η M : ℝ} (hK : 0 < K) (hη : 0 < η) (hg0 : ∀ t, b ≤ t → 0 ≤ g t)
    (hgL : ∀ t t', b ≤ t → t ≤ t' → g t - K * (t' - t) ≤ g t')
    (hint : ∀ t t', b ≤ t → t ≤ t' → IntervalIntegrable g volume t t') :
    ∀ᶠ T in atTop, g T ≤ η ∨ M ≤ ∫ t in b..T, g t := by
  set G : ℝ → ℝ := fun T => ∫ t in b..max b T, g t with hG
  have hGeq : ∀ T, b ≤ T → G T = ∫ t in b..T, g t := fun T hT => by simp only [hG, max_eq_right hT]
  have hGmono : Monotone G := by
    intro x y hxy
    simp only [hG]
    have := intervalIntegral.integral_add_adjacent_intervals (hint b (max b x) le_rfl (le_max_left _ _))
      (hint (max b x) (max b y) (le_max_left _ _) (max_le_max le_rfl hxy))
    have h2 : 0 ≤ ∫ t in max b x..max b y, g t :=
      intervalIntegral.integral_nonneg (max_le_max le_rfl hxy) fun t ht => hg0 t ((le_max_left _ _).trans ht.1)
    linarith
  by_cases hbig : ∃ T1, M ≤ G T1
  · obtain ⟨T1, hT1⟩ := hbig
    filter_upwards [eventually_ge_atTop (max b T1)] with T hT
    right
    rw [← hGeq T ((le_max_left _ _).trans hT)]
    exact hT1.trans (hGmono ((le_max_right _ _).trans hT))
  · push_neg at hbig
    have hbdd : BddAbove (range G) := ⟨M, by rintro _ ⟨T, rfl⟩; exact (hbig T).le⟩
    set h := η / (2 * K) with hh
    have hhpos : 0 < h := by positivity
    set c := η / 2 * h with hc
    have hcpos : 0 < c := by positivity
    obtain ⟨T1, hT1⟩ := exists_lt_of_lt_ciSup (show (⨆ T, G T) - c < ⨆ T, G T by linarith)
    filter_upwards [eventually_ge_atTop (max b T1)] with T hT
    left
    by_contra hgt
    push_neg at hgt
    have hbT : b ≤ T := (le_max_left _ _).trans hT
    have hlow : ∀ t ∈ Icc T (T + h), η / 2 ≤ g t := by
      intro t ht
      have h1 := hgL T t hbT ht.1
      have h2 : K * (t - T) ≤ η / 2 := by
        calc K * (t - T) ≤ K * h := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hK.le
          _ = η / 2 := by rw [hh]; field_simp
      linarith
    have hstep : c ≤ ∫ t in T..T + h, g t := by
      have := intervalIntegral.integral_mono_on (by linarith : T ≤ T + h) intervalIntegrable_const
        (hint T (T + h) hbT (by linarith)) hlow
      have e : ∫ _ in T..T + h, η / 2 = c := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hc]; ring
      rw [e] at this
      exact this
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hint b T le_rfl hbT)
      (hint T (T + h) hbT (by linarith))
    have hG1 := hGeq T hbT
    have hG2 := hGeq (T + h) (by linarith)
    have hup : G (T + h) ≤ ⨆ T, G T := le_ciSup hbdd (T + h)
    have hmo : G T1 ≤ G T := hGmono ((le_max_right _ _).trans hT)
    linarith

/-! ### The model -/

/-- Parameters of the two-link instances: capacity `ν` of link 1, slack `s`, rise `β` per router, extra free-flow
time `δ` of link 2, delay `Δ`, start time `-T0`, and the rates `c j` of the routers before time `0`. -/
structure Net (k : ℕ) where
  ν : ℝ
  s : ℝ
  β : ℝ
  δ : ℝ
  Δ : ℝ
  T0 : ℝ
  c : Fin k → ℝ

/-- A rule with random seed `ω`: router `j`, given its own inflow `u` and the inflows `U` of all routers, sends rate
`R ω j u U t` to link 1 at time `t` and the rest of its inflow to link 2. -/
abbrev Rule (Ω : Type*) (k : ℕ) := Ω → Fin k → (ℝ → ℝ) → (Fin k → ℝ → ℝ) → ℝ → ℝ

/-- Delayed information: at time `t` router `j` uses its own inflow up to `t` and all inflows up to `t - Δ`.
The routing decisions and the queue up to `t - Δ` are functions of the seed and of the inflows up to `t - Δ`,
so this is the information of the model, with a seed shared by all routers. -/
def InfoDelayed {Ω : Type*} {k : ℕ} (Δ : ℝ) (R : Rule Ω k) : Prop :=
  ∀ ω j (u u' : ℝ → ℝ) (U U' : Fin k → ℝ → ℝ) t, (∀ s ≤ t, u s = u' s) →
    (∀ i, ∀ s ≤ t - Δ, U i s = U' i s) → R ω j u U t = R ω j u' U' t

namespace Net

variable {k : ℕ} (N : Net k) {Ω : Type*}

/-- Inflow of router `j` when the routers of `S` rise by `β` at time `0`; the network is empty before `-T0`. -/
def inflow (S : Finset (Fin k)) (j : Fin k) (t : ℝ) : ℝ :=
  if t < -N.T0 then 0 else if t < 0 then N.c j else N.c j + if j ∈ S then N.β else 0

/-- Link-1 rate of router `j` under the rule. -/
def x (R : Rule Ω k) (S : Finset (Fin k)) (ω : Ω) (j : Fin k) (t : ℝ) : ℝ :=
  R ω j (N.inflow S j) (N.inflow S) t

/-- Link-1 inflow of the rule. -/
def f1 (R : Rule Ω k) (S : Finset (Fin k)) (ω : Ω) (t : ℝ) : ℝ := ∑ j, N.x R S ω j t

/-- Net inflow of link 1 since `-T0`. -/
def X (R : Rule Ω k) (S : Finset (Fin k)) (ω : Ω) (t : ℝ) : ℝ := ∫ u in -N.T0..t, (N.f1 R S ω u - N.ν)

/-- Queue of link 1. -/
def q (R : Rule Ω k) (S : Finset (Fin k)) (ω : Ω) (t : ℝ) : ℝ := refl (-N.T0) (N.X R S ω) t

/-- Link-1 inflow of the dynamic system optimum for `S ≠ ∅`: everything before `0`, then exactly `ν`. -/
def opt1 (t : ℝ) : ℝ := if t < -N.T0 then 0 else if t < 0 then N.ν - N.s else N.ν

/-- Link-1 volume of the optimum since `-T0` minus that of the rule. -/
def D (R : Rule Ω k) (S : Finset (Fin k)) (ω : Ω) (t : ℝ) : ℝ := ∫ u in -N.T0..t, (N.opt1 u - N.f1 R S ω u)

/-- Total travel time of the particles entering in `[-T0, T]` under the rule minus that under the optimum: the
extra free-flow time `δ D(T)` of link 2, the waiting time `∫ q` up to `T`, and the remaining wait `q(T)^2/(2ν)` of
the particles queued at `T`, which the first-in-first-out queue serves at rate `ν`. The optimum never queues. -/
def loss (R : Rule Ω k) (S : Finset (Fin k)) (ω : Ω) (T : ℝ) : ℝ :=
  N.δ * N.D R S ω T + (∫ t in -N.T0..T, N.q R S ω t) + N.q R S ω T ^ 2 / (2 * N.ν)

/-- The parameters of Theorem 1: `0 < s ≤ ν`, `β ≥ s`, `δ, Δ > 0`, start before `-Δ`, rates summing to `ν - s`. -/
structure Valid : Prop where
  hk : 1 ≤ k
  hν : 0 < N.ν
  hs : 0 < N.s
  hsν : N.s ≤ N.ν
  hβ : N.s ≤ N.β
  hδ : 0 < N.δ
  hΔ : 0 < N.Δ
  hT0 : N.Δ ≤ N.T0
  hc : ∀ j, 0 ≤ N.c j
  hcs : ∑ j, N.c j = N.ν - N.s

/-- A rule with delayed information that sends between `0` and the whole inflow of each router to link 1, jointly
measurable in seed and time. -/
structure Admissible [MeasurableSpace Ω] (R : Rule Ω k) : Prop where
  info : InfoDelayed N.Δ R
  feas : ∀ S ω j t, 0 ≤ N.x R S ω j t ∧ N.x R S ω j t ≤ N.inflow S j t
  meas : ∀ S j, Measurable fun p : Ω × ℝ => N.x R S p.1 j p.2

/-! ### Path facts -/

variable {N}

lemma inflow_le (hN : N.Valid) (S : Finset (Fin k)) (j : Fin k) (t : ℝ) : N.inflow S j t ≤ N.c j + N.β := by
  have hc := hN.hc j
  have hb : 0 ≤ N.β := hN.hs.le.trans hN.hβ
  unfold inflow
  split_ifs <;> linarith

lemma neg_T0_lt (hN : N.Valid) : -N.T0 < 0 := by linarith [hN.hΔ, hN.hT0]

lemma inflow_neg (hN : N.Valid) (S : Finset (Fin k)) (j : Fin k) {t : ℝ} (ht : t ∈ Ico (-N.T0) 0) :
    N.inflow S j t = N.c j := by
  unfold inflow; rw [if_neg (not_lt.2 ht.1), if_pos ht.2]

lemma inflow_pos (S : Finset (Fin k)) (j : Fin k) {t : ℝ} (hN : N.Valid) (ht : 0 ≤ t) :
    N.inflow S j t = N.c j + if j ∈ S then N.β else 0 := by
  unfold inflow; rw [if_neg (by linarith [neg_T0_lt hN]), if_neg (not_lt.2 ht)]

lemma opt1_pos (hN : N.Valid) {t : ℝ} (ht : 0 ≤ t) : N.opt1 t = N.ν := by
  unfold opt1; rw [if_neg (by linarith [neg_T0_lt hN]), if_neg (not_lt.2 ht)]

lemma opt1_neg {t : ℝ} (ht : t ∈ Ico (-N.T0) 0) : N.opt1 t = N.ν - N.s := by
  unfold opt1; rw [if_neg (not_lt.2 ht.1), if_pos ht.2]

variable [MeasurableSpace Ω] {R : Rule Ω k}

lemma f1_nonneg (hR : N.Admissible R) (S : Finset (Fin k)) (ω : Ω) (t : ℝ) : 0 ≤ N.f1 R S ω t :=
  Finset.sum_nonneg fun j _ => (hR.feas S ω j t).1

lemma f1_le (hN : N.Valid) (hR : N.Admissible R) (S : Finset (Fin k)) (ω : Ω) (t : ℝ) :
    N.f1 R S ω t ≤ N.ν - N.s + k * N.β := by
  calc N.f1 R S ω t ≤ ∑ j, (N.c j + N.β) :=
        Finset.sum_le_sum fun j _ => (hR.feas S ω j t).2.trans (inflow_le hN S j t)
    _ = N.ν - N.s + k * N.β := by
        rw [Finset.sum_add_distrib, hN.hcs]; simp

lemma x_meas (hR : N.Admissible R) (S : Finset (Fin k)) (ω : Ω) (j : Fin k) : Measurable (N.x R S ω j) :=
  (hR.meas S j).comp measurable_prodMk_left

lemma f1_meas (hR : N.Admissible R) (S : Finset (Fin k)) (ω : Ω) : Measurable (N.f1 R S ω) :=
  Finset.measurable_sum _ fun j _ => x_meas hR S ω j

lemma f1_ii (hN : N.Valid) (hR : N.Admissible R) (S : Finset (Fin k)) (ω : Ω) (a b : ℝ) :
    IntervalIntegrable (N.f1 R S ω) volume a b :=
  (intervalIntegrable_const (c := N.ν - N.s + k * N.β)).mono_fun (f1_meas hR S ω).aestronglyMeasurable
    (ae_of_all _ fun t => by
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (f1_nonneg hR S ω t)]
      exact (f1_le hN hR S ω t).trans (le_abs_self _))

lemma x_ii (hN : N.Valid) (hR : N.Admissible R) (S : Finset (Fin k)) (ω : Ω) (j : Fin k) (a b : ℝ) :
    IntervalIntegrable (N.x R S ω j) volume a b :=
  (intervalIntegrable_const (c := N.c j + N.β)).mono_fun (x_meas hR S ω j).aestronglyMeasurable
    (ae_of_all _ fun t => by
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (hR.feas S ω j t).1]
      exact ((hR.feas S ω j t).2.trans (inflow_le hN S j t)).trans (le_abs_self _))

lemma opt1_meas : Measurable N.opt1 :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const)

lemma opt1_ii (hN : N.Valid) (a b : ℝ) : IntervalIntegrable N.opt1 volume a b :=
  (intervalIntegrable_const (c := N.ν)).mono_fun opt1_meas.aestronglyMeasurable
    (ae_of_all _ fun t => by
      have h1 : 0 ≤ N.opt1 t := by unfold opt1; split_ifs <;> linarith [hN.hsν, hN.hν]
      have h2 : N.opt1 t ≤ N.ν := by unfold opt1; split_ifs <;> linarith [hN.hs, hN.hν]
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg h1, Real.norm_eq_abs, abs_of_pos hN.hν]
      exact h2)

lemma X_cont (hN : N.Valid) (hR : N.Admissible R) (S : Finset (Fin k)) (ω : Ω) : Continuous (N.X R S ω) :=
  intervalIntegral.continuous_primitive (fun a b => (f1_ii hN hR S ω a b).sub intervalIntegrable_const) _

lemma X_sub (hN : N.Valid) (hR : N.Admissible R) (S : Finset (Fin k)) (ω : Ω) (t t' : ℝ) :
    N.X R S ω t' - N.X R S ω t = ∫ u in t..t', (N.f1 R S ω u - N.ν) :=
  intervalIntegral.integral_interval_sub_left ((f1_ii hN hR S ω _ _).sub intervalIntegrable_const)
    ((f1_ii hN hR S ω _ _).sub intervalIntegrable_const)

lemma D_sub (hN : N.Valid) (hR : N.Admissible R) (S : Finset (Fin k)) (ω : Ω) (t t' : ℝ) :
    N.D R S ω t' - N.D R S ω t = ∫ u in t..t', (N.opt1 u - N.f1 R S ω u) :=
  intervalIntegral.integral_interval_sub_left ((opt1_ii hN _ _).sub (f1_ii hN hR S ω _ _))
    ((opt1_ii hN _ _).sub (f1_ii hN hR S ω _ _))

lemma q_nonneg (hN : N.Valid) (hR : N.Admissible R) (S : Finset (Fin k)) (ω : Ω) {t : ℝ} (ht : -N.T0 ≤ t) :
    0 ≤ N.q R S ω t :=
  refl_nonneg (X_cont hN hR S ω) ht

/-- The queue falls at rate at most `ν`. -/
lemma q_fall (hN : N.Valid) (hR : N.Admissible R) (S : Finset (Fin k)) (ω : Ω) {t t' : ℝ} (ht : -N.T0 ≤ t)
    (htt : t ≤ t') : N.q R S ω t - N.ν * (t' - t) ≤ N.q R S ω t' := by
  have h1 := refl_sub_ge (X_cont hN hR S ω) ht htt
  have h2 := X_sub hN hR S ω t t'
  have h3 : ∫ _ in t..t', (-N.ν) ≤ ∫ u in t..t', (N.f1 R S ω u - N.ν) :=
    intervalIntegral.integral_mono_on htt intervalIntegrable_const
      ((f1_ii hN hR S ω _ _).sub intervalIntegrable_const) fun u _ => by linarith [f1_nonneg hR S ω u]
  rw [intervalIntegral.integral_const, smul_eq_mul] at h3
  simp only [q] at h1 ⊢
  nlinarith

lemma q_eq (S : Finset (Fin k)) (ω : Ω) :
    N.q R S ω = fun t => N.X R S ω t + -min 0 (runInf (-N.T0) (N.X R S ω) t) := by
  funext t; simp only [q, refl]; ring

lemma q_ii (hN : N.Valid) (hR : N.Admissible R) (S : Finset (Fin k)) (ω : Ω) {t t' : ℝ} (ht : -N.T0 ≤ t)
    (htt : t ≤ t') : IntervalIntegrable (N.q R S ω) volume t t' := by
  rw [q_eq]
  refine ((X_cont hN hR S ω).intervalIntegrable _ _).add (MonotoneOn.intervalIntegrable ?_)
  refine (refl_monotoneOn (X_cont hN hR S ω)).mono ?_
  rw [uIcc_of_le htt]
  exact fun u hu => ht.trans hu.1

/-- `D + q` never decreases from time `0` on. -/
lemma Dq_mono (hN : N.Valid) (hR : N.Admissible R) (S : Finset (Fin k)) (ω : Ω) {t t' : ℝ} (ht : 0 ≤ t)
    (htt : t ≤ t') : N.D R S ω t + N.q R S ω t ≤ N.D R S ω t' + N.q R S ω t' := by
  have h1 := refl_sub_ge (X_cont hN hR S ω) (by linarith [neg_T0_lt hN] : -N.T0 ≤ t) htt
  have h2 := X_sub hN hR S ω t t'
  have h3 := D_sub hN hR S ω t t'
  have h4 : ∫ u in t..t', (N.opt1 u - N.f1 R S ω u) = -∫ u in t..t', (N.f1 R S ω u - N.ν) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le htt] at hu
    simp only [opt1_pos hN (ht.trans hu.1)]
    ring
  simp only [q] at h1 ⊢
  linarith

lemma D0_nonneg (hN : N.Valid) (hR : N.Admissible R) (S : Finset (Fin k)) (ω : Ω) : 0 ≤ N.D R S ω 0 := by
  unfold D
  rw [intervalIntegral.integral_of_le (neg_T0_lt hN).le, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_nonneg measurableSet_Ioo fun u hu => ?_
  have hu' : u ∈ Ico (-N.T0) 0 := ⟨hu.1.le, hu.2⟩
  have : N.f1 R S ω u ≤ ∑ j, N.c j :=
    Finset.sum_le_sum fun j _ => (hR.feas S ω j u).2.trans (inflow_neg hN S j hu').le
  rw [opt1_neg hu', ← hN.hcs]
  linarith

lemma D_Delta (hN : N.Valid) (hR : N.Admissible R) (S : Finset (Fin k)) (ω : Ω) :
    N.D R S ω N.Δ = N.D R S ω 0 + N.ν * N.Δ - ∫ u in (0:ℝ)..N.Δ, N.f1 R S ω u := by
  have h := D_sub hN hR S ω 0 N.Δ
  have h2 : ∫ u in (0:ℝ)..N.Δ, (N.opt1 u - N.f1 R S ω u) = ∫ u in (0:ℝ)..N.Δ, (N.ν - N.f1 R S ω u) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hN.hΔ.le] at hu
    simp only [opt1_pos hN hu.1]
  rw [h2, intervalIntegral.integral_sub intervalIntegrable_const (f1_ii hN hR S ω _ _),
    intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

lemma q_Delta (hN : N.Valid) (hR : N.Admissible R) (S : Finset (Fin k)) (ω : Ω) :
    (∫ u in (0:ℝ)..N.Δ, N.f1 R S ω u) - N.ν * N.Δ ≤ N.q R S ω N.Δ := by
  have h1 := refl_ge_sub (X_cont hN hR S ω) (⟨(neg_T0_lt hN).le, hN.hΔ.le⟩ : (0:ℝ) ∈ Icc (-N.T0) N.Δ)
  have h2 := X_sub hN hR S ω 0 N.Δ
  rw [intervalIntegral.integral_sub (f1_ii hN hR S ω _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at h2
  simp only [q]
  linarith

/-! ### Loss bounds for one realization -/

lemma loss_ge_main (hN : N.Valid) (hR : N.Admissible R) (S : Finset (Fin k)) (ω : Ω) {T : ℝ} (hT : N.Δ ≤ T) :
    N.δ * (N.D R S ω N.Δ + N.q R S ω N.Δ) - N.δ * N.q R S ω T + N.q R S ω T ^ 2 / (2 * N.ν) +
      ∫ t in N.Δ..T, N.q R S ω t ≤ N.loss R S ω T := by
  have ha : -N.T0 ≤ N.Δ := by linarith [hN.hΔ, hN.hT0]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (q_ii hN hR S ω le_rfl ha)
    (q_ii hN hR S ω ha hT)
  have hfirst : 0 ≤ ∫ t in -N.T0..N.Δ, N.q R S ω t :=
    intervalIntegral.integral_nonneg ha fun t ht => q_nonneg hN hR S ω ht.1
  have hmono := Dq_mono hN hR S ω hN.hΔ.le hT
  have := mul_le_mul_of_nonneg_left hmono hN.hδ.le
  unfold loss
  nlinarith

lemma sq_term (hN : N.Valid) (y : ℝ) : -(N.ν * N.δ ^ 2 / 2) ≤ y ^ 2 / (2 * N.ν) - N.δ * y := by
  have hν := hN.hν
  have e : y ^ 2 / (2 * N.ν) - N.δ * y + N.ν * N.δ ^ 2 / 2 = (y - N.ν * N.δ) ^ 2 / (2 * N.ν) := by
    field_simp; ring
  have : 0 ≤ (y - N.ν * N.δ) ^ 2 / (2 * N.ν) := by positivity
  linarith

lemma loss_ge_int (hN : N.Valid) (hR : N.Admissible R) (S : Finset (Fin k)) (ω : Ω) {T : ℝ} (hT : N.Δ ≤ T) :
    -(N.ν * N.δ ^ 2 / 2) + ∫ t in N.Δ..T, N.q R S ω t ≤ N.loss R S ω T := by
  have h1 := loss_ge_main hN hR S ω hT
  have h2 := Dq_mono hN hR S ω le_rfl hN.hΔ.le
  have h3 := D0_nonneg hN hR S ω
  have h4 := q_nonneg hN hR S ω (neg_T0_lt hN).le
  have h5 : 0 ≤ N.δ * (N.D R S ω N.Δ + N.q R S ω N.Δ) := mul_nonneg hN.hδ.le (by linarith)
  have h6 := sq_term hN (N.q R S ω T)
  linarith

/-- After time `Δ` the queue needs area at least `q(Δ)^2/(2ν)`, counting the remaining wait at `T`. -/
lemma tri (hN : N.Valid) (hR : N.Admissible R) (S : Finset (Fin k)) (ω : Ω) {T : ℝ} (hT : N.Δ ≤ T) :
    N.q R S ω N.Δ ^ 2 / (2 * N.ν) ≤ (∫ t in N.Δ..T, N.q R S ω t) + N.q R S ω T ^ 2 / (2 * N.ν) := by
  have hν := hN.hν
  have ha : -N.T0 ≤ N.Δ := by linarith [hN.hΔ, hN.hT0]
  set A := N.q R S ω N.Δ with hA
  have hA0 : 0 ≤ A := q_nonneg hN hR S ω ha
  have hlin : ∀ c d, ∫ t in c..d, (A - N.ν * (t - N.Δ)) = (A + N.ν * N.Δ) * (d - c) - N.ν * ((d ^ 2 - c ^ 2) / 2) := by
    intro c d
    have e : (fun t => A - N.ν * (t - N.Δ)) = fun t => (A + N.ν * N.Δ) - N.ν * t := by funext t; ring
    rw [e, intervalIntegral.integral_sub (f := fun _ => A + N.ν * N.Δ) (g := fun t => N.ν * t)
      intervalIntegrable_const ((continuous_const.mul continuous_id).intervalIntegrable _ _),
      intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
    ring
  have hlin_ii : ∀ c d, IntervalIntegrable (fun t => A - N.ν * (t - N.Δ)) volume c d := fun c d =>
    (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _
  have hge : ∀ c, N.Δ ≤ c → ∫ t in N.Δ..c, (A - N.ν * (t - N.Δ)) ≤ ∫ t in N.Δ..c, N.q R S ω t := fun c hc =>
    intervalIntegral.integral_mono_on hc (hlin_ii _ _) (q_ii hN hR S ω ha hc) fun t ht =>
      q_fall hN hR S ω ha ht.1
  have hqT0 : 0 ≤ N.q R S ω T := q_nonneg hN hR S ω (ha.trans hT)
  set h := T - N.Δ with hh
  rcases le_total A (N.ν * h) with hc | hc
  · set E := N.Δ + A / N.ν with hE
    have hΔE : N.Δ ≤ E := by have : 0 ≤ A / N.ν := div_nonneg hA0 hν.le; linarith
    have hET : E ≤ T := by
      have : A / N.ν ≤ h := by rw [div_le_iff₀ hν]; linarith
      linarith
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (q_ii hN hR S ω ha hΔE)
      (q_ii hN hR S ω (ha.trans hΔE) hET)
    have hrest : 0 ≤ ∫ t in E..T, N.q R S ω t :=
      intervalIntegral.integral_nonneg hET fun t ht => q_nonneg hN hR S ω (ha.trans (hΔE.trans ht.1))
    have h1 := hge E hΔE
    rw [hlin] at h1
    have e : (A + N.ν * N.Δ) * (E - N.Δ) - N.ν * ((E ^ 2 - N.Δ ^ 2) / 2) = A ^ 2 / (2 * N.ν) := by
      rw [hE]; field_simp; ring
    have : 0 ≤ N.q R S ω T ^ 2 / (2 * N.ν) := by positivity
    linarith
  · have h1 := hge T hT
    rw [hlin] at h1
    have hqT : A - N.ν * h ≤ N.q R S ω T := by have := q_fall hN hR S ω ha hT; rw [hh]; linarith
    have hpos : 0 ≤ A - N.ν * h := by linarith
    have hsq : (A - N.ν * h) ^ 2 / (2 * N.ν) ≤ N.q R S ω T ^ 2 / (2 * N.ν) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hpos hqT 2) (by positivity)
    have e : (A + N.ν * N.Δ) * (T - N.Δ) - N.ν * ((T ^ 2 - N.Δ ^ 2) / 2) + (A - N.ν * h) ^ 2 / (2 * N.ν) =
        A ^ 2 / (2 * N.ν) := by
      rw [hh]; field_simp; ring
    linarith

end Net

end

end OldInfo
