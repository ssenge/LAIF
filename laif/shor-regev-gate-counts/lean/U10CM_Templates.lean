import ShorG

/-! Fixed window schedules and the logarithmic exponent of multiplication. -/

namespace U10CM
open Filter ShorB ShorC
noncomputable section

abbrev Output := ℕ → ℕ → ℕ → List Bool

def product : Output := fun n x y => bits (2 * n) (x * y)

structure Phase where
  window : List ℕ
  budget : ℕ
  update : List Bool → List Bool

def Phase.step (p : Phase) (l : List Bool) : List Bool :=
  p.update (p.window.map (fun i => l.getD i false) ++ l.drop p.window.length)

structure Schedule where
  width : ℕ
  steps : List Phase
  op : Phase → List Ins

def Schedule.phases (S : Schedule) : RProg :=
  S.steps.map fun p => ⟨p.window, S.op p, p.budget⟩

def Schedule.run (S : Schedule) (l : List Bool) : List Bool :=
  S.steps.foldl (fun u p => p.step u) l

abbrev Templates := ℕ → ℕ → Schedule

def theta (j : ℕ) : ℝ := 1 / 2 + 1 / ((j : ℝ) + 2)

/-- [1, Theorem 5.1 and Sections 6.2, 6.3]. For template j the fixed record
windows, phase budgets and output locations depend only on the input width.
The phase durations are upper budgets, including the cost of the fixed layout. -/
def P_j (F : Output) (T : Templates) (j : ℕ) : Prop :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
    let S := T j n
    1 ≤ S.width ∧ (S.width : ℝ) ≤ B * Real.log n ∧
    (∀ p ∈ S.steps, S.width ≤ p.budget ∧ (p.budget : ℝ) ≤ B * (S.width : ℝ) ^ 2) ∧
    ((S.steps.map Phase.budget).sum : ℝ) ≤ B * n * (1 + Real.log n) ^ theta j ∧
    ∀ x y : ℕ, x < 2 ^ n → y < 2 ^ n →
      (S.run (bits n x ++ bits n y)).take (2 * n) = F n x y

/-- [8, oblivious simulation theorem], local cost form of Lemma 5 of Theorem 1.
A phase of budget t has at most A t log(A t) gates including copies.
The record operations have the wire arities of the fixed schedule. -/
def PhaseSimulation (T : Templates) (j : ℕ) : Prop :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ n : ℕ in atTop,
    ValidC (T j n).phases.circ (2 * n) ∧
    ∀ p ∈ (T j n).steps, (∀ l, runC ((T j n).op p) l = p.update l) ∧
      (sizeC ((T j n).op p) : ℝ) ≤ A * p.budget * Real.log (A * p.budget)

lemma compiled_run (S : Schedule)
    (h : ∀ p ∈ S.steps, ∀ l, runC (S.op p) l = p.update l) (l : List Bool) :
    runC S.phases.circ l = S.run l := by
  rw [run_circ]
  obtain ⟨w, ps, op⟩ := S
  simp only [Schedule.phases, Schedule.run, RProg.sem] at h ⊢
  induction ps generalizing l with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.foldl_cons, RStep.sem, Phase.step, h p (by simp)]
    apply ih
    exact fun q hq => h q (by simp [hq])

lemma compiled_time (S : Schedule) : S.phases.time = (S.steps.map Phase.budget).sum := by
  simp [Schedule.phases, RProg.time, Function.comp_def]

lemma sum_phases (P : RProg) (D : ℝ)
    (h : ∀ p ∈ P, (sizeC p.op : ℝ) ≤ D * p.dur) :
    (sizeC P.circ : ℝ) ≤ D * P.time := by
  rw [sizeC_circ]
  unfold RProg.time
  induction P with
  | nil => simp
  | cons p P ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
    exact add_le_add (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

lemma phase_log {A B L t δ : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hL : 1 ≤ L) (ht : 1 ≤ t) (hu : t ≤ B * (B * L) ^ 2) (hd : 0 < δ) :
    Real.log (A * t) ≤ ((A * B ^ 3) ^ (δ / 2) / (δ / 2)) * L ^ δ := by
  have ha : 0 < A := by linarith
  have hb : 0 < B := by linarith
  have hl : 0 < L := by linarith
  have ht' : 0 < t := by linarith
  have hu' : A * t ≤ A * B ^ 3 * L ^ 2 := by
    calc
      _ ≤ A * (B * (B * L) ^ 2) := mul_le_mul_of_nonneg_left hu ha.le
      _ = _ := by ring
  have he : (L ^ (2 : ℕ)) ^ (δ / 2) = L ^ δ := by
    rw [← Real.rpow_natCast_mul hl.le]
    congr 1
    push_cast
    ring
  calc
    _ ≤ Real.log (A * B ^ 3 * L ^ 2) := Real.log_le_log (by positivity) hu'
    _ ≤ (A * B ^ 3 * L ^ 2) ^ (δ / 2) / (δ / 2) :=
      Real.log_le_rpow_div (by positivity) (by positivity)
    _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity), he]; ring

/-- The extra exponent δ pays for simulation within a window. -/
lemma fixed_template {F : Output} {T : Templates} {j : ℕ}
    (hp : P_j F T j) (hs : PhaseSimulation T j) {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
      (sizeC (T j n).phases.circ : ℝ) ≤ K * n * Real.log n ^ (theta j + δ) := by
  obtain ⟨B, hB, hP⟩ := hp
  obtain ⟨A, hA, hS⟩ := hs
  let D := (A * B ^ 3) ^ (δ / 2) / (δ / 2)
  have ha : 0 < A := by linarith
  have hb : 0 < B := by linarith
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨A * D * B * 2 ^ theta j, ?_⟩
  filter_upwards [hP, hS, ShorD.eventually_one_le_log] with n hn hs' hL
  obtain ⟨hw, hw', ht, htime, _⟩ := hn
  rw [← compiled_time] at htime
  have hl : 0 < Real.log n := by linarith
  have ht' : 0 ≤ theta j := by unfold theta; positivity
  have hpow : (1 + Real.log n) ^ theta j ≤ 2 ^ theta j * Real.log n ^ theta j := by
    rw [← Real.mul_rpow (by norm_num) hl.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith) ht'
  have hstep : ∀ p ∈ (T j n).phases,
      (sizeC p.op : ℝ) ≤ (A * D * Real.log n ^ δ) * p.dur := by
    intro q hq
    unfold Schedule.phases at hq
    obtain ⟨p, hpstep, rfl⟩ := List.mem_map.mp hq
    obtain ⟨hlo, hhi⟩ := ht p hpstep
    have hu : (p.budget : ℝ) ≤ B * (B * Real.log n) ^ 2 := by
      exact hhi.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw' 2) hb.le)
    have h1 : (1 : ℝ) ≤ p.budget := by exact_mod_cast hw.trans hlo
    change (sizeC ((T j n).op p) : ℝ) ≤ A * D * Real.log n ^ δ * p.budget
    calc
      _ ≤ A * p.budget * Real.log (A * p.budget) := (hs'.2 p hpstep).2
      _ ≤ A * p.budget * (D * Real.log n ^ δ) :=
        mul_le_mul_of_nonneg_left (phase_log hA hB hL h1 hu hd) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ A * D * Real.log n ^ δ * ((T j n).phases.time : ℝ) := sum_phases _ _ hstep
    _ ≤ A * D * Real.log n ^ δ * (B * n * (2 ^ theta j * Real.log n ^ theta j)) :=
      mul_le_mul_of_nonneg_left
        (htime.trans (mul_le_mul_of_nonneg_left hpow (by positivity))) (by positivity)
    _ = _ := by rw [Real.rpow_add hl]; ring

/-- The largest available index among the first n indices tends to infinity. -/
lemma diagonal (Q : ℕ → ℕ → Prop) (h : ∀ k, ∀ᶠ n in atTop, Q k n) :
    ∃ J : ℕ → ℕ, Tendsto J atTop atTop ∧ ∀ᶠ n in atTop, Q (J n) n := by
  classical
  let J := fun n : ℕ => Nat.findGreatest (fun k => Q k n) n
  refine ⟨J, tendsto_atTop.2 (fun k => ?_), ?_⟩
  · filter_upwards [h k, eventually_ge_atTop k] with n hn hk
    exact Nat.le_findGreatest (P := fun i => Q i n) hk hn
  · filter_upwards [h 0] with n hn
    exact Nat.findGreatest_spec (P := fun i => Q i n) (Nat.zero_le n) hn

def slack (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

lemma slack_pos (k : ℕ) : 0 < slack k := by unfold slack; positivity

def Realizes (F : Output) (n : ℕ) (c : List Ins) : Prop :=
  ValidC c (2 * n) ∧ ∀ x y : ℕ, x < 2 ^ n → y < 2 ^ n →
    (runC c (bits n x ++ bits n y)).take (2 * n) = F n x y

/-- An input independent choice of template with a vanishing exponent loss. -/
theorem theorem1 {T : Templates} {F : Output}
    (hp : ∀ j : ℕ, 1 ≤ j → P_j F T j) (hs : ∀ j : ℕ, 1 ≤ j → PhaseSimulation T j) :
    ∃ J : ℕ → ℕ, ∃ ε : ℕ → ℝ, Tendsto J atTop atTop ∧ Tendsto ε atTop (nhds 0) ∧
      ∀ᶠ n : ℕ in atTop,
        let c := (T (J n + 1) n).phases.circ
        Realizes F n c ∧ (sizeC c : ℝ) ≤ n * Real.log n ^ (1 / 2 + ε n) := by
  let Q := fun k n : ℕ =>
    let c := (T (k + 1) n).phases.circ
    Realizes F n c ∧ (sizeC c : ℝ) ≤ n * Real.log n ^ (1 / 2 + 3 * slack k)
  have hQ : ∀ k, ∀ᶠ n in atTop, Q k n := by
    intro k
    have h := hp (k + 1) (by omega)
    have s := hs (k + 1) (by omega)
    obtain ⟨K, hK⟩ := fixed_template h s (slack_pos k)
    obtain ⟨_, _, hP⟩ := h
    obtain ⟨_, _, hS⟩ := s
    filter_upwards [hK, hP, hS, ShorD.eventually_one_le_log,
      ShorD.eventually_log_rpow_ge K _ (slack_pos k)] with n hsize hm hv hL hconst
    refine ⟨⟨hv.1, ?_⟩, hsize.trans ?_⟩
    · intro x y hx hy
      rw [compiled_run (T (k + 1) n) (fun p h => (hv.2 p h).1)]
      exact hm.2.2.2.2 x y hx hy
    · have hl : 0 < Real.log n := by linarith
      have hθ : theta (k + 1) ≤ 1 / 2 + slack k := by
        unfold theta slack
        rw [Nat.cast_succ]
        have hdiv : 1 / ((k : ℝ) + 1 + 2) ≤ 1 / ((k : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
      calc
        _ ≤ Real.log n ^ slack k * n * Real.log n ^ (theta (k + 1) + slack k) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hconst (by positivity)) (by positivity)
        _ = n * Real.log n ^ (slack k + (theta (k + 1) + slack k)) := by
          rw [Real.rpow_add hl (slack k)]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) (by positivity)
  obtain ⟨J, hJ, hsel⟩ := diagonal Q hQ
  refine ⟨J, fun n => 3 * slack (J n), hJ, ?_, hsel⟩
  have h0 : Tendsto slack atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using (h0.comp hJ).const_mul (3 : ℝ)

lemma cost_of_exponent {c : ℕ → List Ins} {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (nhds 0))
    (h : ∀ᶠ n : ℕ in atTop, Realizes product n (c n) ∧
      (sizeC (c n) : ℝ) ≤ n * Real.log n ^ (1 / 2 + ε n)) :
    Thm1Cost (1 / 2) ShorG.Msize := by
  apply ShorG.thm1Cost_of_family (e := 1 / 2) (by norm_num)
  intro δ hd
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((h.and (hε.eventually (gt_mem_nhds hd))).and ShorD.eventually_one_le_log)
  refine ⟨1, N, fun n hn => ?_⟩
  obtain ⟨⟨⟨hr, hsize⟩, he⟩, hl⟩ := hN n hn
  refine ⟨c n, hr.1, hr.2, hsize.trans ?_⟩
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl
    (by change ε n < δ at he; linarith)) (by positivity)

/-- Theorem 1 for the 2n output bits of the product. -/
theorem multiplication {T : Templates}
    (hp : ∀ j : ℕ, 1 ≤ j → P_j product T j)
    (hs : ∀ j : ℕ, 1 ≤ j → PhaseSimulation T j) :
    (∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧ ∀ᶠ n : ℕ in atTop,
      ∃ c : List Ins, ValidC c (2 * n) ∧ ComputesMul n c ∧
        (sizeC c : ℝ) ≤ n * Real.log n ^ (1 / 2 + ε n)) ∧
    Thm1Cost (1 / 2) ShorG.Msize := by
  obtain ⟨J, ε, _, he, hc⟩ := theorem1 hp hs
  refine ⟨⟨ε, he, ?_⟩, cost_of_exponent (c := fun n => (T (J n + 1) n).phases.circ) he hc⟩
  filter_upwards [hc] with n hn
  exact ⟨_, hn.1.1, hn.1.2, hn.2⟩

end
end U10CM
