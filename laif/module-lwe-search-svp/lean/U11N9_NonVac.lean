import Mathlib
import U11M3_Main
import U11N9_Main

/-!
# Non-vacuity instances and failing cases

1. Deterministic one-point system `detSys`: satisfies `I_R1`, `I_R2`, `I_R3`, and `I_C197`
   with `ε0 = 0` (and every `ε0 ≥ 0`), and achieves `Reach = 1` and `ReachDec = 1`.
   Instantiated concretely on `U11M3.P0` and `U11M3.stdLat` for `reach_ge`, `prop22Fl_RW`,
   `iterate_budget_success`, and `iterCore_RW`.
2. Failing case (a): `segFailSys` drops `I_R2` by giving a segment of weight `p > 0` with
   `nearP = 0`; `I_R1` and `I_C197` still hold with `ε0 = 0`, while `Reach ≤ 1 - p < 1`.
3. Failing case (b): with `ε0 = ε1 / l` (or `ε0 = ε1 / (c * l)` for `0 < c < 3`) at `l = 1`,
   the budget `(l + 2) * ε0` strictly exceeds `ε1`.
-/

open Real

namespace U11N9

/-! ## Deterministic one-point system (`Reach = 1`) -/

/-- Deterministic one-round system with one-point probability spaces: every round returns an
admissible decoder with next sampler `U11M3.exactS X` and `lastP = 1`. -/
noncomputable def detSys {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P) : RoundSys X where
  DecT := Unit
  SegT := Unit
  Ω := fun _ _ => Unit
  instFintype := fun _ _ => inferInstance
  μ := fun _ _ _ => 1
  μ_nonneg := fun _ _ _ => zero_le_one
  μ_sum := fun _ _ => by simp
  result := fun _ _ _ => .inl ()
  nextS := fun _ => U11M3.exactS X
  decOK := fun _ => True
  segBad := fun _ => False
  nearP := fun _ => 1
  nearP_nonneg := fun _ => zero_le_one
  nearP_le_one := fun _ => le_rfl
  lastP := fun _ => 1
  lastP_nonneg := fun _ => zero_le_one
  lastP_le_one := fun _ => le_rfl

lemma detSys_I_R1 {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P)
    (step : ℝ → ℝ) (rMin hi : ℝ) (N : ℕ) {ε0 : ℝ} (hε0 : 0 ≤ ε0) :
    I_R1 (detSys X) step rMin hi N ε0 := by
  intro r _ S _
  unfold prob
  change 1 - ε0 ≤ ∑ _ : Unit, (1 : ℝ) *
    ind ((∃ U : Unit, (Sum.inl () : Unit ⊕ Unit) = .inl U ∧ True ∧
        U11M3.Accurate X (U11M3.exactS X) (step r / (P.q : ℝ)) hi N) ∨
      (∃ g : Unit, (Sum.inl () : Unit ⊕ Unit) = .inr g ∧ False))
  rw [Fintype.sum_unique]
  have hcond :
      (∃ U : Unit, (Sum.inl () : Unit ⊕ Unit) = .inl U ∧ True ∧
        U11M3.Accurate X (U11M3.exactS X) (step r / (P.q : ℝ)) hi N) ∨
      (∃ g : Unit, (Sum.inl () : Unit ⊕ Unit) = .inr g ∧ False) :=
    Or.inl ⟨(), rfl, trivial, U11M3.exactS_accurate X _ _ _⟩
  rw [ind_pos hcond, mul_one]
  linarith

lemma detSys_I_R2 {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P)
    {ε0 : ℝ} (hε0 : 0 ≤ ε0) :
    I_R2 (detSys X) ε0 := by
  intro g _
  show 1 - ε0 ≤ 1
  linarith

lemma detSys_I_R3 {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P)
    (HSmooth : ℝ → Prop) (rMin hi : ℝ) (N : ℕ) {ε0 : ℝ} (hε0 : 0 ≤ ε0) :
    I_R3 (detSys X) HSmooth rMin hi N ε0 := by
  intro r _ _ S _
  unfold prob
  change ∑ _ : Unit, (1 : ℝ) *
    ind (∃ g : Unit, (Sum.inl () : Unit ⊕ Unit) = .inr g) ≤ ε0
  rw [Fintype.sum_unique]
  have hno : ¬ ∃ g : Unit, (Sum.inl () : Unit ⊕ Unit) = .inr g := by
    rintro ⟨g, hg⟩
    cases hg
  rw [ind_neg hno, mul_zero]
  exact hε0

lemma detSys_I_C197 {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P)
    {ε0 : ℝ} (hε0 : 0 ≤ ε0) :
    I_C197 (detSys X) ε0 := by
  intro U _
  show 1 - ε0 ≤ 1
  linarith

/-- For the deterministic one-point system, `Reach = 1` for every round count, radius, and
sampler. -/
theorem detSys_reach_eq_one {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P)
    (step : ℝ → ℝ) (j : ℕ) (r : ℝ) (S : U11M3.Sampler X) :
    Reach (detSys X) step j r S = 1 := by
  induction j generalizing r S with
  | zero =>
    unfold Reach
    rw [← (detSys X).μ_sum r S]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    have hres : (detSys X).result r S ω = .inl () := rfl
    have hlast : (detSys X).lastP () = 1 := rfl
    have hok : (detSys X).decOK () := trivial
    rw [hres]; dsimp only
    simp only [hok, ite_true, hlast, mul_one]
  | succ j ih =>
    unfold Reach
    rw [← (detSys X).μ_sum r S]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    have hres : (detSys X).result r S ω = .inl () := rfl
    have hok : (detSys X).decOK () := trivial
    rw [hres]; dsimp only
    simp only [hok, ite_true, ih, mul_one]

/-- For the deterministic one-point system, `ReachDec = 1` for every round count, radius, and
sampler. -/
theorem detSys_reachDec_eq_one {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P)
    (step : ℝ → ℝ) (j : ℕ) (r : ℝ) (S : U11M3.Sampler X) :
    ReachDec (detSys X) step j r S = 1 := by
  induction j generalizing r S with
  | zero =>
    unfold ReachDec
    rw [← (detSys X).μ_sum r S]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    have hres : (detSys X).result r S ω = .inl () := rfl
    have hlast : (detSys X).lastP () = 1 := rfl
    have hok : (detSys X).decOK () := trivial
    rw [hres]; dsimp only
    simp only [hok, ite_true, hlast, mul_one]
  | succ j ih =>
    unfold ReachDec
    rw [← (detSys X).μ_sum r S]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    have hres : (detSys X).result r S ω = .inl () := rfl
    have hok : (detSys X).decOK () := trivial
    rw [hres]; dsimp only
    simp only [hok, ite_true, ih, mul_one]

/-! ## Non-vacuity of `reach_ge`, `reachDec_ge`, `prop22Fl_RW`, and `iterate_budget_success` -/

lemma cond_P0 : MlweC.Cond 3 U11M3.P0 := by
  refine ⟨le_rfl, ?_, ?_⟩
  · have : Nat.totient 3 = 2 := by decide
    simp [U11M3.P0, this]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num [U11M3.P0, MlweC.Par.n]

/-- Concrete constant `C1 > 0` for `U11M3.P0` and `Ce = 1` ensuring `RoundOK`. -/
noncomputable def C1_ex : ℝ := (1 / 2) / (4 * 2 * (MlweC.kappa 1 U11M3.P0 + 1))

lemma C1_ex_pos : 0 < C1_ex := by
  unfold C1_ex
  have : 0 ≤ MlweC.kappa 1 U11M3.P0 := Real.sqrt_nonneg _
  positivity

lemma roundOK_P0 : MlweC.RoundOK C1_ex (MlweC.kappa 1 U11M3.P0) U11M3.P0 := by
  set κ := MlweC.kappa 1 U11M3.P0 with hκ
  have hκ0 : 0 ≤ κ := Real.sqrt_nonneg _
  have hα : 0 < U11M3.P0.α := by norm_num [U11M3.P0]
  have hq2 : 2 ≤ U11M3.P0.q := by norm_num [U11M3.P0]
  have hn : (U11M3.P0.n : ℝ) = 2 := by norm_num [U11M3.P0, MlweC.Par.n]
  have hαval : U11M3.P0.α = 1 / 2 := rfl
  have hqval : (U11M3.P0.q : ℝ) = 2 := by norm_num [U11M3.P0]
  have hCk : C1_ex * κ ≤ 1 / 16 := by
    unfold C1_ex
    rw [← hκ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hsqrt : Real.sqrt 2 ≤ 2 := by
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [← h4]
    exact Real.sqrt_le_sqrt (by norm_num)
  refine MlweC.roundOK_of_cond hα hq2 C1_ex_pos.le hκ0 ?_
  rw [hn, hαval, hqval]
  calc 2 * C1_ex * Real.sqrt 2 * κ
      = 2 * Real.sqrt 2 * (C1_ex * κ) := by ring
    _ ≤ 2 * 2 * (1 / 16) :=
        mul_le_mul (by linarith) hCk (mul_nonneg C1_ex_pos.le hκ0) (by norm_num)
    _ ≤ (1 / 2) * 2 := by norm_num

/-- Non-vacuity of `reach_ge` and `reachDec_ge`: for the deterministic one-point system on
`U11M3.stdLat`, all four interface hypotheses hold with `ε0 = 0`, `U11M3.exactS` is accurate,
and `Reach = ReachDec = 1`. -/
theorem nonvac_reach_ge (step : ℝ → ℝ) (j : ℕ) (r : ℝ) :
    I_R1 (detSys U11M3.stdLat) step 0 10 1 0 ∧
    I_R2 (detSys U11M3.stdLat) 0 ∧
    I_R3 (detSys U11M3.stdLat) (fun _ => True) 0 10 1 0 ∧
    I_C197 (detSys U11M3.stdLat) 0 ∧
    U11M3.Accurate U11M3.stdLat (U11M3.exactS U11M3.stdLat) (r / (U11M3.P0.q : ℝ)) 10 1 ∧
    Reach (detSys U11M3.stdLat) step j r (U11M3.exactS U11M3.stdLat) = 1 ∧
    ReachDec (detSys U11M3.stdLat) step j r (U11M3.exactS U11M3.stdLat) = 1 :=
  ⟨detSys_I_R1 _ _ _ _ _ le_rfl, detSys_I_R2 _ le_rfl,
    detSys_I_R3 _ _ _ _ _ le_rfl, detSys_I_C197 _ le_rfl,
    U11M3.exactS_accurate _ _ _ _,
    detSys_reach_eq_one _ _ _ _ _,
    detSys_reachDec_eq_one _ _ _ _ _⟩

/-- Concrete instance of `RWInst` on `U11M3.P0` and `U11M3.stdLat` with `ε1 = 1 / 4` and
`r0 = 4`. -/
noncomputable def rwInstEx : RWInst C1_ex 1 3 U11M3.P0 where
  hN := inferInstance
  X := U11M3.stdLat
  sys := detSys U11M3.stdLat
  S0 := U11M3.exactS U11M3.stdLat
  r0 := 4
  hi := 10
  N := 1
  ε1 := 1 / 4
  hr0 := by norm_num
  hε1 := by norm_num
  hS0 := U11M3.exactS_accurate _ _ _ _
  hR1 := detSys_I_R1 _ _ _ _ _
    (div_nonneg (by norm_num) (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
  hR2 := detSys_I_R2 _
    (div_nonneg (by norm_num) (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
  hC197 := detSys_I_C197 _
    (div_nonneg (by norm_num) (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))

/-- Non-vacuity of `iterate_budget_success`, `prop22Fl_RW`, and `iterCore_RW`: the concrete
instance `rwInstEx` satisfies all hypotheses of `iterate_budget_success` and `iterCore_RW`, and
attains `Reach = 1 ≥ 1 - 1 / 4`. -/
theorem nonvac_iterate :
    let ct := MlweB.contr C1_ex (U11M3.P0.n : ℝ) (MlweC.kappa 1 U11M3.P0) U11M3.P0.α (U11M3.P0.q : ℝ)
    let l := roundCount ct (U11M3.P0.q : ℝ) 4
    MlweC.Cond 3 U11M3.P0 ∧
    MlweC.RoundOK C1_ex (MlweC.kappa 1 U11M3.P0) U11M3.P0 ∧
    1 ≤ l ∧
    Reach (detSys U11M3.stdLat) (clampStep (U11M3.P0.q : ℝ) ct) (l - 1)
      (max 4 (U11M3.P0.q : ℝ)) (U11M3.exactS U11M3.stdLat) = 1 ∧
    (1 - (1 / 4 : ℝ) ≤
      Reach rwInstEx.sys (clampStep (U11M3.P0.q : ℝ) ct) (l - 1)
        (max rwInstEx.r0 (U11M3.P0.q : ℝ)) rwInstEx.S0) ∧
    RedRW C1_ex 1 3 U11M3.P0
      (Real.sqrt (2 * (U11M3.P0.n : ℝ)) * (1 / MlweC.sw C1_ex (MlweC.kappa 1 U11M3.P0) U11M3.P0 1)) := by
  intro ct l
  have hRed : RedRW C1_ex 1 3 U11M3.P0
      (Real.sqrt (2 * (U11M3.P0.n : ℝ)) * (1 / MlweC.sw C1_ex (MlweC.kappa 1 U11M3.P0) U11M3.P0 1)) :=
    iterCore_RW C1_ex_pos one_pos 3 U11M3.P0 cond_P0 roundOK_P0
  exact ⟨cond_P0, roundOK_P0, roundCount_pos _ _ _, detSys_reach_eq_one _ _ _ _ _,
    (hRed rwInstEx).1, hRed⟩

/-! ## Failing case (a): dropping `I_R2` -/

/-- Two-point system in which a non-decodable segment with `nearP = 0` is returned with
probability `p` and an admissible decoder with `lastP = 1` is returned with probability `1 - p`. -/
noncomputable def segFailSys {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : RoundSys X where
  DecT := Unit
  SegT := Unit
  Ω := fun _ _ => Bool
  instFintype := fun _ _ => inferInstance
  μ := fun _ _ b => cond b (1 - p) p
  μ_nonneg := fun _ _ b => by cases b <;> dsimp only [cond] <;> linarith
  μ_sum := fun _ _ => by rw [Fintype.sum_bool]; dsimp only [cond]; ring
  result := fun _ _ b => cond b (.inl ()) (.inr ())
  nextS := fun _ => U11M3.exactS X
  decOK := fun _ => True
  segBad := fun _ => True
  nearP := fun _ => 0
  nearP_nonneg := fun _ => le_rfl
  nearP_le_one := fun _ => zero_le_one
  lastP := fun _ => 1
  lastP_nonneg := fun _ => zero_le_one
  lastP_le_one := fun _ => le_rfl

lemma segFailSys_I_R1 {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (step : ℝ → ℝ) (rMin hi : ℝ) (N : ℕ) :
    I_R1 (segFailSys X p hp0 hp1) step rMin hi N 0 := by
  intro r _ S _
  unfold prob
  change 1 - 0 ≤ ∑ b : Bool, cond b (1 - p) p *
    ind ((∃ U : Unit, cond b (Sum.inl () : Unit ⊕ Unit) (.inr ()) = .inl U ∧ True ∧
        U11M3.Accurate X (U11M3.exactS X) (step r / (P.q : ℝ)) hi N) ∨
      (∃ g : Unit, cond b (Sum.inl () : Unit ⊕ Unit) (.inr ()) = .inr g ∧ True))
  rw [Fintype.sum_bool]
  dsimp only [cond]
  have ht :
      (∃ U : Unit, (Sum.inl () : Unit ⊕ Unit) = .inl U ∧ True ∧
        U11M3.Accurate X (U11M3.exactS X) (step r / (P.q : ℝ)) hi N) ∨
      (∃ g : Unit, (Sum.inl () : Unit ⊕ Unit) = .inr g ∧ True) :=
    Or.inl ⟨(), rfl, trivial, U11M3.exactS_accurate X _ _ _⟩
  have hf :
      (∃ U : Unit, (Sum.inr () : Unit ⊕ Unit) = .inl U ∧ True ∧
        U11M3.Accurate X (U11M3.exactS X) (step r / (P.q : ℝ)) hi N) ∨
      (∃ g : Unit, (Sum.inr () : Unit ⊕ Unit) = .inr g ∧ True) :=
    Or.inr ⟨(), rfl, trivial⟩
  rw [ind_pos ht, ind_pos hf]
  linarith

lemma segFailSys_I_C197 {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    I_C197 (segFailSys X p hp0 hp1) 0 := by
  intro U _
  show 1 - 0 ≤ 1
  norm_num

lemma segFailSys_not_I_R2 {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ¬ I_R2 (segFailSys X p hp0 hp1) 0 := by
  intro h
  have := h () trivial
  change 1 - 0 ≤ (0 : ℝ) at this
  linarith

lemma segFailSys_seg_prob {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : ℝ) (S : U11M3.Sampler X) :
    prob ((segFailSys X p hp0 hp1).μ r S)
      (fun ω => ∃ g, (segFailSys X p hp0 hp1).result r S ω = .inr g ∧
        (segFailSys X p hp0 hp1).nearP g = 0) = p := by
  unfold prob
  change ∑ b : Bool, cond b (1 - p) p *
    ind (∃ g : Unit, cond b (Sum.inl () : Unit ⊕ Unit) (.inr ()) = .inr g ∧ (0 : ℝ) = 0) = p
  rw [Fintype.sum_bool]
  dsimp only [cond]
  have hno : ¬ ∃ g : Unit, (Sum.inl () : Unit ⊕ Unit) = .inr g ∧ (0 : ℝ) = 0 := by
    rintro ⟨g, hg, _⟩
    cases hg
  have hyes : ∃ g : Unit, (Sum.inr () : Unit ⊕ Unit) = .inr g ∧ (0 : ℝ) = 0 :=
    ⟨(), rfl, rfl⟩
  rw [ind_neg hno, ind_pos hyes]
  ring

/-- For `segFailSys X p`, `Reach ≤ 1 - p = 1 - μ(segment)` for every `j`, `r`, `S`. -/
theorem segFailSys_reach_le {P : MlweC.Par} [NeZero P.N] (X : U11M3.ModLat P)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (step : ℝ → ℝ) (j : ℕ) (r : ℝ) (S : U11M3.Sampler X) :
    Reach (segFailSys X p hp0 hp1) step j r S ≤ 1 - p := by
  have h := reach_le_sub_zero_seg (segFailSys X p hp0 hp1) step j r S
  rwa [segFailSys_seg_prob] at h

/-- Failing case (a): dropping `I_R2` invalidates `reach_ge`. On `U11M3.stdLat` with segment
probability `1 / 2` and `nearP = 0`, both `I_R1` and `I_C197` hold at `ε0 = 0`, while `I_R2`
fails and `Reach ≤ 1 / 2 < 1 = 1 - (j + 2) * 0`. -/
theorem failing_drop_R2 (step : ℝ → ℝ) (j : ℕ) (r : ℝ) :
    let sys := segFailSys U11M3.stdLat (1 / 2) (by norm_num) (by norm_num)
    I_R1 sys step 0 10 1 0 ∧
    I_C197 sys 0 ∧
    ¬ I_R2 sys 0 ∧
    Reach sys step j r (U11M3.exactS U11M3.stdLat) ≤ 1 / 2 ∧
    ¬ (1 - ((j : ℝ) + 2) * 0 ≤ Reach sys step j r (U11M3.exactS U11M3.stdLat)) := by
  intro sys
  have hle : Reach sys step j r (U11M3.exactS U11M3.stdLat) ≤ 1 / 2 := by
    have := segFailSys_reach_le U11M3.stdLat (1 / 2) (by norm_num) (by norm_num) step j r
      (U11M3.exactS U11M3.stdLat)
    linarith
  refine ⟨segFailSys_I_R1 _ _ _ _ _ _ _ _, segFailSys_I_C197 _ _ _ _,
    segFailSys_not_I_R2 _ _ _ _, hle, ?_⟩
  intro hge
  linarith

/-! ## Failing case (b): necessity of the budget constant -/

/-- Failing case (b), concrete numbers: with `ε0 = ε1 / l` instead of `ε1 / (4 * l)` at `l = 1`
and `ε1 = 1 / 4`, the accumulated error `(l + 2) * ε0 = 3 / 4` exceeds `ε1 = 1 / 4`. -/
theorem failing_budget_no_const :
    let l : ℕ := 1
    let ε1 : ℝ := 1 / 4
    let ε0 : ℝ := ε1 / (l : ℝ)
    ((l : ℝ) + 2) * ε0 = 3 / 4 ∧ ¬ (((l : ℝ) + 2) * ε0 ≤ ε1) := by
  intro l ε1 ε0
  dsimp only [l, ε1, ε0]
  norm_num

/-- Failing case (b), general constant threshold: for any constant `c` with `0 < c < 3` and any
`ε1 > 0`, choosing `ε0 = ε1 / (c * l)` at `l = 1` gives `(l + 2) * ε0 > ε1`. -/
theorem failing_budget_small_const {c ε1 : ℝ} (hc0 : 0 < c) (hc3 : c < 3) (hε1 : 0 < ε1) :
    ¬ ((((1 : ℕ) : ℝ) + 2) * (ε1 / (c * ((1 : ℕ) : ℝ))) ≤ ε1) := by
  push_cast
  rw [mul_one, mul_div_assoc', div_le_iff₀ hc0]
  intro h
  nlinarith

end U11N9
