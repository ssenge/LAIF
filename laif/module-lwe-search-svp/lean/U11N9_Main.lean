import Mathlib
import MlweB
import MlweC
import MlweG
import U11C4_Iter
import U11M3_World
import U11M4_Main
import U11N9_Iface

/-!
# Round recursion, union-bound invariant, and project-shape iteration step

Main definitions and results:
* `Reach`                   multi-round success probability by recursion on the remaining rounds
* `ReachDec`                decoder-only multi-round success probability (smooth case)
* `reach_ge`                union-bound lower bound `Reach ≥ 1 - (j + 2) * ε0`
* `reachDec_ge`             smooth-case lower bound `ReachDec ≥ 1 - (2 * j + 3) * ε0`
* `reach_le_sub_zero_seg`   upper bound `Reach ≤ 1 - prob(segment with nearP = 0)`
* `roundsTo`, `roundCount`  least contraction power reaching a target radius
* `GoodX`                   budgeted reachability invariant in terms of `Reach`
* `prop22Fl_RW`             one-round project-shape step on `GoodX`
* `iterate_budget_success`  `l`-round success probability `≥ 1 - (l + 2) * ε0 ≥ 1 - ε1`
                            via `U11M4.iter_floor_budget` and `U11M4.budget_le`
* `iterCore_of_budget`, `iterCore_RW`, `monoRed_RW`, `thm5a_RW`
                            assembly into `MlweC.IterCore` and `MlweC.Thm5aStmt`
-/

open Real

namespace U11N9

open Classical in
/-- One round of the iteration at radius `r` on sampler `S`, continuing with `cont` on the next
sampler of an admissible decoder, `0` on a rejected decoder, and `nearP` on a segment. -/
noncomputable def oneRound {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P}
    (sys : RoundSys X) (r : ℝ) (cont : U11M3.Sampler X → ℝ) (S : U11M3.Sampler X) : ℝ :=
  ∑ ω : sys.Ω r S, sys.μ r S ω *
    match sys.result r S ω with
    | .inl U => if sys.decOK U then cont (sys.nextS U) else 0
    | .inr g => sys.nearP g

open Classical in
/-- Multi-round success probability by recursion on the number `j` of rounds remaining after the
current round. At `j = 0`, one final round is run at radius `r` on `S`, evaluating `lastP U` on
an admissible decoder `U`, `0` on a rejected decoder, and `nearP g` on a segment `g`. At `j + 1`,
an admissible decoder `U` continues recursively with `j` remaining rounds at radius `step r` on
`nextS U`. -/
noncomputable def Reach {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P}
    (sys : RoundSys X) (step : ℝ → ℝ) : ℕ → ℝ → U11M3.Sampler X → ℝ
  | 0, r, S =>
    ∑ ω : sys.Ω r S, sys.μ r S ω *
      match sys.result r S ω with
      | .inl U => if sys.decOK U then sys.lastP U else 0
      | .inr g => sys.nearP g
  | j + 1, r, S =>
    ∑ ω : sys.Ω r S, sys.μ r S ω *
      match sys.result r S ω with
      | .inl U => if sys.decOK U then Reach sys step j (step r) (sys.nextS U) else 0
      | .inr g => sys.nearP g

open Classical in
/-- Decoder-only multi-round success probability (segments are counted as `0`). -/
noncomputable def ReachDec {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P}
    (sys : RoundSys X) (step : ℝ → ℝ) : ℕ → ℝ → U11M3.Sampler X → ℝ
  | 0, r, S =>
    ∑ ω : sys.Ω r S, sys.μ r S ω *
      match sys.result r S ω with
      | .inl U => if sys.decOK U then sys.lastP U else 0
      | .inr _ => 0
  | j + 1, r, S =>
    ∑ ω : sys.Ω r S, sys.μ r S ω *
      match sys.result r S ω with
      | .inl U => if sys.decOK U then ReachDec sys step j (step r) (sys.nextS U) else 0
      | .inr _ => 0

/-! ## Basic bounds on `Reach` and `ReachDec` -/

lemma reach_nonneg {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P}
    (sys : RoundSys X) (step : ℝ → ℝ) (j : ℕ) (r : ℝ) (S : U11M3.Sampler X) :
    0 ≤ Reach sys step j r S := by
  induction j generalizing r S with
  | zero =>
    unfold Reach
    refine Finset.sum_nonneg (fun ω _ => mul_nonneg (sys.μ_nonneg r S ω) ?_)
    cases sys.result r S ω with
    | inl U =>
      dsimp only
      split_ifs
      · exact sys.lastP_nonneg U
      · exact le_rfl
    | inr g => exact sys.nearP_nonneg g
  | succ j ih =>
    unfold Reach
    refine Finset.sum_nonneg (fun ω _ => mul_nonneg (sys.μ_nonneg r S ω) ?_)
    cases sys.result r S ω with
    | inl U =>
      dsimp only
      split_ifs
      · exact ih (step r) (sys.nextS U)
      · exact le_rfl
    | inr g => exact sys.nearP_nonneg g

lemma reach_le_one {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P}
    (sys : RoundSys X) (step : ℝ → ℝ) (j : ℕ) (r : ℝ) (S : U11M3.Sampler X) :
    Reach sys step j r S ≤ 1 := by
  induction j generalizing r S with
  | zero =>
    unfold Reach
    rw [← sys.μ_sum r S]
    refine Finset.sum_le_sum (fun ω _ => ?_)
    have hμ := sys.μ_nonneg r S ω
    cases sys.result r S ω with
    | inl U =>
      dsimp only
      split_ifs
      · have := sys.lastP_le_one U; nlinarith
      · linarith
    | inr g =>
      dsimp only
      have := sys.nearP_le_one g; nlinarith
  | succ j ih =>
    unfold Reach
    rw [← sys.μ_sum r S]
    refine Finset.sum_le_sum (fun ω _ => ?_)
    have hμ := sys.μ_nonneg r S ω
    cases sys.result r S ω with
    | inl U =>
      dsimp only
      split_ifs
      · have := ih (step r) (sys.nextS U); nlinarith
      · linarith
    | inr g =>
      dsimp only
      have := sys.nearP_le_one g; nlinarith

lemma reachDec_nonneg {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P}
    (sys : RoundSys X) (step : ℝ → ℝ) (j : ℕ) (r : ℝ) (S : U11M3.Sampler X) :
    0 ≤ ReachDec sys step j r S := by
  induction j generalizing r S with
  | zero =>
    unfold ReachDec
    refine Finset.sum_nonneg (fun ω _ => mul_nonneg (sys.μ_nonneg r S ω) ?_)
    cases sys.result r S ω with
    | inl U =>
      dsimp only
      split_ifs
      · exact sys.lastP_nonneg U
      · exact le_rfl
    | inr _ => exact le_rfl
  | succ j ih =>
    unfold ReachDec
    refine Finset.sum_nonneg (fun ω _ => mul_nonneg (sys.μ_nonneg r S ω) ?_)
    cases sys.result r S ω with
    | inl U =>
      dsimp only
      split_ifs
      · exact ih (step r) (sys.nextS U)
      · exact le_rfl
    | inr _ => exact le_rfl

/-- Upper bound showing that any probability mass placed on segments with `nearP = 0` directly
subtracts from `Reach`. -/
theorem reach_le_sub_zero_seg {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P}
    (sys : RoundSys X) (step : ℝ → ℝ) (j : ℕ) (r : ℝ) (S : U11M3.Sampler X) :
    Reach sys step j r S ≤
      1 - prob (sys.μ r S) (fun ω => ∃ g, sys.result r S ω = .inr g ∧ sys.nearP g = 0) := by
  have hsum :
      1 - prob (sys.μ r S) (fun ω => ∃ g, sys.result r S ω = .inr g ∧ sys.nearP g = 0) =
      ∑ ω : sys.Ω r S, sys.μ r S ω *
        (1 - ind (∃ g, sys.result r S ω = .inr g ∧ sys.nearP g = 0)) := by
    unfold prob
    calc 1 - ∑ ω : sys.Ω r S, sys.μ r S ω *
            ind (∃ g, sys.result r S ω = .inr g ∧ sys.nearP g = 0)
        = ∑ ω : sys.Ω r S, sys.μ r S ω -
          ∑ ω : sys.Ω r S, sys.μ r S ω *
            ind (∃ g, sys.result r S ω = .inr g ∧ sys.nearP g = 0) := by
          rw [sys.μ_sum r S]
      _ = ∑ ω : sys.Ω r S, (sys.μ r S ω - sys.μ r S ω *
            ind (∃ g, sys.result r S ω = .inr g ∧ sys.nearP g = 0)) :=
          (Finset.sum_sub_distrib _ _).symm
      _ = ∑ ω : sys.Ω r S, sys.μ r S ω *
            (1 - ind (∃ g, sys.result r S ω = .inr g ∧ sys.nearP g = 0)) :=
          Finset.sum_congr rfl (fun ω _ => by ring)
  rw [hsum]
  cases j with
  | zero =>
    unfold Reach
    refine Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left ?_ (sys.μ_nonneg r S ω))
    by_cases hA : ∃ g, sys.result r S ω = .inr g ∧ sys.nearP g = 0
    · rw [ind_pos hA, sub_self]
      obtain ⟨g, hg, h0⟩ := hA
      rw [hg]; dsimp only; exact h0.le
    · rw [ind_neg hA, sub_zero]
      cases sys.result r S ω with
      | inl U =>
        dsimp only
        split_ifs
        · exact sys.lastP_le_one U
        · exact zero_le_one
      | inr g => exact sys.nearP_le_one g
  | succ j =>
    unfold Reach
    refine Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left ?_ (sys.μ_nonneg r S ω))
    by_cases hA : ∃ g, sys.result r S ω = .inr g ∧ sys.nearP g = 0
    · rw [ind_pos hA, sub_self]
      obtain ⟨g, hg, h0⟩ := hA
      rw [hg]; dsimp only; exact h0.le
    · rw [ind_neg hA, sub_zero]
      cases sys.result r S ω with
      | inl U =>
        dsimp only
        split_ifs
        · exact reach_le_one sys step j (step r) (sys.nextS U)
        · exact zero_le_one
      | inr g => exact sys.nearP_le_one g

/-! ## Union-bound induction on `Reach` and `ReachDec` -/

lemma sum_ge_mul_prob {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) {A : Ω → Prop} {c : ℝ}
    (hA : ∀ ω, A ω → c ≤ f ω) :
    prob μ A * c ≤ ∑ ω, μ ω * f ω := by
  unfold prob
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun ω _ => ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hμ ω)
  by_cases h : A ω
  · rw [ind_pos h, one_mul]
    exact hA ω h
  · rw [ind_neg h, zero_mul]
    exact hf ω

/-- Union-bound lower bound on `Reach`: if `I_R1`, `I_R2`, and `I_C197` hold with per-round
error `0 ≤ ε0`, the input sampler `S` is accurate on `[r / q, hi]` for `N` vectors, and every
round radius `step^[k] r` (`k ≤ j`) is at least `rMin`, then
`Reach sys step j r S ≥ 1 - (j + 2) * ε0`. -/
theorem reach_ge {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P}
    (sys : RoundSys X) (step : ℝ → ℝ) {rMin hi ε0 : ℝ} {N : ℕ}
    (hε0 : 0 ≤ ε0)
    (hR1 : I_R1 sys step rMin hi N ε0)
    (hR2 : I_R2 sys ε0)
    (hC197 : I_C197 sys ε0) :
    ∀ (j : ℕ) (r : ℝ) (S : U11M3.Sampler X),
      (∀ k ≤ j, rMin ≤ step^[k] r) →
      U11M3.Accurate X S (r / (P.q : ℝ)) hi N →
      1 - ((j : ℝ) + 2) * ε0 ≤ Reach sys step j r S := by
  intro j
  induction j with
  | zero =>
    intro r S hr hS
    by_cases hneg : 1 - ε0 ≤ 0
    · have h0 := reach_nonneg sys step 0 r S
      push_cast
      linarith
    · push Not at hneg
      have hprob := hR1 r (hr 0 le_rfl) S hS
      have hsum :
          prob (sys.μ r S) (fun ω =>
            (∃ U, sys.result r S ω = .inl U ∧ sys.decOK U ∧
              U11M3.Accurate X (sys.nextS U) (step r / (P.q : ℝ)) hi N) ∨
            (∃ g, sys.result r S ω = .inr g ∧ sys.segBad g)) * (1 - ε0) ≤
          Reach sys step 0 r S := by
        unfold Reach
        refine sum_ge_mul_prob (sys.μ_nonneg r S) ?_ ?_
        · intro ω
          cases sys.result r S ω with
          | inl U =>
            dsimp only
            split_ifs
            · exact sys.lastP_nonneg U
            · exact le_rfl
          | inr g => exact sys.nearP_nonneg g
        · intro ω hω
          rcases hω with ⟨U, hU, hok, _⟩ | ⟨g, hg, hbad⟩
          · rw [hU]; dsimp only; simp only [hok, ite_true]
            exact hC197 U hok
          · rw [hg]; dsimp only
            exact hR2 g hbad
      have hquad : 1 - (((0 : ℕ) : ℝ) + 2) * ε0 ≤ (1 - ε0) * (1 - ε0) := by
        push_cast; nlinarith
      exact hquad.trans ((mul_le_mul_of_nonneg_right hprob hneg.le).trans hsum)
  | succ j ih =>
    intro r S hr hS
    set b : ℝ := ((j : ℝ) + 2) * ε0 with hbdef
    have hb0 : 0 ≤ b := by positivity
    by_cases hneg : 1 - b ≤ 0
    · have h0 := reach_nonneg sys step (j + 1) r S
      have hle : 1 - (((j + 1 : ℕ) : ℝ) + 2) * ε0 ≤ 0 := by
        push_cast; rw [hbdef] at hneg; nlinarith
      linarith
    · push Not at hneg
      have hprob := hR1 r (hr 0 (Nat.zero_le _)) S hS
      have hsum :
          prob (sys.μ r S) (fun ω =>
            (∃ U, sys.result r S ω = .inl U ∧ sys.decOK U ∧
              U11M3.Accurate X (sys.nextS U) (step r / (P.q : ℝ)) hi N) ∨
            (∃ g, sys.result r S ω = .inr g ∧ sys.segBad g)) * (1 - b) ≤
          Reach sys step (j + 1) r S := by
        unfold Reach
        refine sum_ge_mul_prob (sys.μ_nonneg r S) ?_ ?_
        · intro ω
          cases sys.result r S ω with
          | inl U =>
            dsimp only
            split_ifs
            · exact reach_nonneg sys step j (step r) (sys.nextS U)
            · exact le_rfl
          | inr g => exact sys.nearP_nonneg g
        · intro ω hω
          rcases hω with ⟨U, hU, hok, hacc⟩ | ⟨g, hg, hbad⟩
          · rw [hU]; dsimp only; simp only [hok, ite_true]
            have hr' : ∀ k ≤ j, rMin ≤ step^[k] (step r) := by
              intro k hk
              rw [← Function.iterate_succ_apply]
              exact hr (k + 1) (Nat.succ_le_succ hk)
            exact ih (step r) (sys.nextS U) hr' hacc
          · rw [hg]; dsimp only
            have h1 := hR2 g hbad
            have h2 : ε0 ≤ b := by rw [hbdef]; nlinarith
            linarith
      have hquad : 1 - (((j + 1 : ℕ) : ℝ) + 2) * ε0 ≤ (1 - ε0) * (1 - b) := by
        push_cast
        rw [hbdef]
        nlinarith [mul_nonneg hε0 (by positivity : (0 : ℝ) ≤ ((j : ℝ) + 2) * ε0)]
      exact hquad.trans ((mul_le_mul_of_nonneg_right hprob hneg.le).trans hsum)

/-- Smooth-case union-bound lower bound on `ReachDec`: under `I_R1`, `I_R3`, and `I_C197`, if
every round radius `step^[k] r` (`k ≤ j`) satisfies `rMin ≤ step^[k] r` and `HSmooth`, then the
decoder-only success probability is at least `1 - (2 * j + 3) * ε0`. -/
theorem reachDec_ge {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P}
    (sys : RoundSys X) (step : ℝ → ℝ) (HSmooth : ℝ → Prop) {rMin hi ε0 : ℝ} {N : ℕ}
    (hε0 : 0 ≤ ε0)
    (hR1 : I_R1 sys step rMin hi N ε0)
    (hR3 : I_R3 sys HSmooth rMin hi N ε0)
    (hC197 : I_C197 sys ε0) :
    ∀ (j : ℕ) (r : ℝ) (S : U11M3.Sampler X),
      (∀ k ≤ j, rMin ≤ step^[k] r ∧ HSmooth (step^[k] r)) →
      U11M3.Accurate X S (r / (P.q : ℝ)) hi N →
      1 - (2 * (j : ℝ) + 3) * ε0 ≤ ReachDec sys step j r S := by
  have hdecProb : ∀ r S, rMin ≤ r → HSmooth r → U11M3.Accurate X S (r / (P.q : ℝ)) hi N →
      1 - 2 * ε0 ≤ prob (sys.μ r S) (fun ω =>
        ∃ U, sys.result r S ω = .inl U ∧ sys.decOK U ∧
          U11M3.Accurate X (sys.nextS U) (step r / (P.q : ℝ)) hi N) := by
    intro r S hr hsm hS
    have h1 := hR1 r hr S hS
    have h3 := hR3 r hr hsm S hS
    have hor := prob_or_le (sys.μ_nonneg r S)
      (fun ω => ∃ U, sys.result r S ω = .inl U ∧ sys.decOK U ∧
        U11M3.Accurate X (sys.nextS U) (step r / (P.q : ℝ)) hi N)
      (fun ω => ∃ g, sys.result r S ω = .inr g ∧ sys.segBad g)
    have hseg : prob (sys.μ r S) (fun ω => ∃ g, sys.result r S ω = .inr g ∧ sys.segBad g) ≤
        prob (sys.μ r S) (fun ω => ∃ g, sys.result r S ω = .inr g) :=
      prob_mono (sys.μ_nonneg r S) (fun _ ⟨g, hg, _⟩ => ⟨g, hg⟩)
    linarith
  intro j
  induction j with
  | zero =>
    intro r S hr hS
    by_cases hneg : 1 - ε0 ≤ 0
    · have h0 := reachDec_nonneg sys step 0 r S
      push_cast; linarith
    · push Not at hneg
      have hprob := hdecProb r S (hr 0 le_rfl).1 (hr 0 le_rfl).2 hS
      have hsum :
          prob (sys.μ r S) (fun ω =>
            ∃ U, sys.result r S ω = .inl U ∧ sys.decOK U ∧
              U11M3.Accurate X (sys.nextS U) (step r / (P.q : ℝ)) hi N) * (1 - ε0) ≤
          ReachDec sys step 0 r S := by
        unfold ReachDec
        refine sum_ge_mul_prob (sys.μ_nonneg r S) ?_ ?_
        · intro ω
          cases sys.result r S ω with
          | inl U =>
            dsimp only
            split_ifs
            · exact sys.lastP_nonneg U
            · exact le_rfl
          | inr _ => exact le_rfl
        · intro ω ⟨U, hU, hok, _⟩
          rw [hU]; dsimp only; simp only [hok, ite_true]
          exact hC197 U hok
      have hquad : 1 - (2 * ((0 : ℕ) : ℝ) + 3) * ε0 ≤ (1 - 2 * ε0) * (1 - ε0) := by
        push_cast; nlinarith
      exact hquad.trans ((mul_le_mul_of_nonneg_right hprob hneg.le).trans hsum)
  | succ j ih =>
    intro r S hr hS
    set b : ℝ := (2 * (j : ℝ) + 3) * ε0 with hbdef
    by_cases hneg : 1 - b ≤ 0
    · have h0 := reachDec_nonneg sys step (j + 1) r S
      have hle : 1 - (2 * ((j + 1 : ℕ) : ℝ) + 3) * ε0 ≤ 0 := by
        push_cast; rw [hbdef] at hneg; nlinarith
      linarith
    · push Not at hneg
      have hprob := hdecProb r S (hr 0 (Nat.zero_le _)).1 (hr 0 (Nat.zero_le _)).2 hS
      have hsum :
          prob (sys.μ r S) (fun ω =>
            ∃ U, sys.result r S ω = .inl U ∧ sys.decOK U ∧
              U11M3.Accurate X (sys.nextS U) (step r / (P.q : ℝ)) hi N) * (1 - b) ≤
          ReachDec sys step (j + 1) r S := by
        unfold ReachDec
        refine sum_ge_mul_prob (sys.μ_nonneg r S) ?_ ?_
        · intro ω
          cases sys.result r S ω with
          | inl U =>
            dsimp only
            split_ifs
            · exact reachDec_nonneg sys step j (step r) (sys.nextS U)
            · exact le_rfl
          | inr _ => exact le_rfl
        · intro ω ⟨U, hU, hok, hacc⟩
          rw [hU]; dsimp only; simp only [hok, ite_true]
          have hr' : ∀ k ≤ j, rMin ≤ step^[k] (step r) ∧ HSmooth (step^[k] (step r)) := by
            intro k hk
            rw [← Function.iterate_succ_apply]
            exact hr (k + 1) (Nat.succ_le_succ hk)
          exact ih (step r) (sys.nextS U) hr' hacc
      have hquad : 1 - (2 * ((j + 1 : ℕ) : ℝ) + 3) * ε0 ≤ (1 - 2 * ε0) * (1 - b) := by
        push_cast
        rw [hbdef]
        nlinarith [mul_nonneg hε0 (by positivity : (0 : ℝ) ≤ (2 * (j : ℝ) + 3) * ε0)]
      exact hquad.trans ((mul_le_mul_of_nonneg_right hprob hneg.le).trans hsum)

/-! ## Radius schedule, round count, and `GoodX` -/

lemma accurate_mono_lo {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P}
    {S : U11M3.Sampler X} {lo lo' hi : ℝ} {N : ℕ}
    (hle : lo ≤ lo') (h : U11M3.Accurate X S lo hi N) :
    U11M3.Accurate X S lo' hi N := by
  intro σ hσ
  exact h σ (fun i => ⟨hle.trans (hσ i).1, (hσ i).2⟩)

/-- Clamped radius transition `r ↦ max q (ct * r)` (floor at `q`). -/
def clampStep (q ct r : ℝ) : ℝ := max q (ct * r)

lemma clampStep_iterate_ge_q {q ct r : ℝ} (hq : q ≤ r) (k : ℕ) :
    q ≤ (clampStep q ct)^[k] r := by
  cases k with
  | zero => exact hq
  | succ k =>
    rw [Function.iterate_succ_apply']
    exact le_max_left _ _

lemma clampStep_iterate_eq {q ct r : ℝ} (hct0 : 0 ≤ ct) (hct1 : ct ≤ 1)
    (hq0 : 0 ≤ q) (hqr : q ≤ r) (k : ℕ) :
    (clampStep q ct)^[k] r = max q (ct ^ k * r) := by
  induction k with
  | zero =>
    simp [max_eq_right hqr]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold clampStep
    rw [mul_max_of_nonneg q (ct ^ k * r) hct0, ← max_assoc]
    have hctq : ct * q ≤ q := by nlinarith
    rw [max_eq_left hctq]
    congr 1
    ring

lemma I_R1_clampStep {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P}
    {sys : RoundSys X} {ct hi ε0 : ℝ} {N : ℕ}
    (hq : (0 : ℝ) < P.q)
    (hR1 : I_R1 sys (fun r => ct * r) (P.q : ℝ) hi N ε0) :
    I_R1 sys (clampStep (P.q : ℝ) ct) (P.q : ℝ) hi N ε0 := by
  intro r hr S hS
  refine (hR1 r hr S hS).trans (prob_mono (sys.μ_nonneg r S) ?_)
  intro ω hω
  rcases hω with ⟨U, hU, hok, hacc⟩ | ⟨g, hg, hbad⟩
  · left
    refine ⟨U, hU, hok, accurate_mono_lo ?_ hacc⟩
    exact div_le_div_of_nonneg_right (le_max_right (P.q : ℝ) (ct * r)) hq.le
  · exact Or.inr ⟨g, hg, hbad⟩

lemma lt_one_of_le_inv_sqrt_two {ct : ℝ} (hct : ct ≤ 1 / Real.sqrt 2) : ct < 1 := by
  have : 1 / Real.sqrt 2 < 1 := by
    rw [div_lt_one (by positivity)]
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

lemma exists_pow_mul_le {ct r1 r : ℝ} (hct0 : 0 < ct) (hct1 : ct < 1) (hr : 0 < r) :
    ∃ k : ℕ, ct ^ k * r1 ≤ r := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hct0.le hct1
  have := (ht.mul_const r1).eventually (ge_mem_nhds (show (0 : ℝ) * r1 < r by simpa using hr))
  exact this.exists

open Classical in
/-- Least power `k` such that `ct ^ k * r1 ≤ r` (or `0` if none exists). -/
noncomputable def roundsTo (ct r1 r : ℝ) : ℕ :=
  if h : ∃ k : ℕ, ct ^ k * r1 ≤ r then Nat.find h else 0

lemma roundsTo_eq_find {ct r1 r : ℝ} (hex : ∃ k : ℕ, ct ^ k * r1 ≤ r) :
    roundsTo ct r1 r = Nat.find hex := by
  unfold roundsTo; simp [hex]

lemma roundsTo_spec {ct r1 r : ℝ} (hct0 : 0 < ct) (hct1 : ct < 1) (hr : 0 < r) :
    ct ^ roundsTo ct r1 r * r1 ≤ r := by
  have hex := exists_pow_mul_le (r1 := r1) hct0 hct1 hr
  rw [roundsTo_eq_find hex]
  exact Nat.find_spec hex

lemma roundsTo_min {ct r1 r : ℝ} (hct0 : 0 < ct) (hct1 : ct < 1) (hr : 0 < r)
    {j : ℕ} (hj : j < roundsTo ct r1 r) : r < ct ^ j * r1 := by
  have hex := exists_pow_mul_le (r1 := r1) hct0 hct1 hr
  rw [roundsTo_eq_find hex] at hj
  exact not_le.1 (Nat.find_min hex hj)

lemma roundsTo_le_of_le {ct r1 r : ℝ} {k : ℕ} (hk : ct ^ k * r1 ≤ r) :
    roundsTo ct r1 r ≤ k := by
  have hex : ∃ m : ℕ, ct ^ m * r1 ≤ r := ⟨k, hk⟩
  rw [roundsTo_eq_find hex]
  exact Nat.find_min' hex hk

lemma roundsTo_eq_zero {ct r1 r : ℝ} (hr : r1 ≤ r) : roundsTo ct r1 r = 0 :=
  Nat.eq_zero_of_le_zero (roundsTo_le_of_le (k := 0) (by simpa using hr))

lemma roundsTo_anti {ct r1 r r' : ℝ} (hct0 : 0 < ct) (hct1 : ct < 1)
    (hr : 0 < r) (hrr : r ≤ r') : roundsTo ct r1 r' ≤ roundsTo ct r1 r :=
  roundsTo_le_of_le ((roundsTo_spec hct0 hct1 hr).trans hrr)

lemma roundsTo_mul_le {ct r1 r : ℝ} (hct0 : 0 < ct) (hct1 : ct < 1) (hr : 0 < r) :
    roundsTo ct r1 (ct * r) ≤ roundsTo ct r1 r + 1 := by
  apply roundsTo_le_of_le
  have hspec := roundsTo_spec (r1 := r1) hct0 hct1 hr
  have : ct * (ct ^ roundsTo ct r1 r * r1) ≤ ct * r := mul_le_mul_of_nonneg_left hspec hct0.le
  convert this using 1
  ring

/-- The round count `l ≥ 1`: the least positive integer `l` such that
`ct ^ (l - 1) * max r0 q ≤ q`. -/
noncomputable def roundCount (ct q r0 : ℝ) : ℕ :=
  roundsTo ct (max r0 q) q + 1

lemma roundCount_pos (ct q r0 : ℝ) : 1 ≤ roundCount ct q r0 :=
  Nat.succ_le_succ (Nat.zero_le _)

lemma roundCount_eq_of_spec {ct q r0 : ℝ} (hct0 : 0 < ct) (hct1 : ct < 1) (hq : 0 < q)
    {l : ℕ} (hl : 1 ≤ l) (hle : ct ^ (l - 1) * max r0 q ≤ q)
    (hmin : ∀ j < l - 1, q < ct ^ j * max r0 q) :
    l = roundCount ct q r0 := by
  unfold roundCount
  have h1 : roundsTo ct (max r0 q) q ≤ l - 1 := roundsTo_le_of_le hle
  have h2 : l - 1 ≤ roundsTo ct (max r0 q) q := by
    by_contra hlt
    push Not at hlt
    have hspec := roundsTo_spec (r1 := max r0 q) hct0 hct1 hq
    linarith [hmin (roundsTo ct (max r0 q) q) hlt]
  omega

lemma pred_roundCount_le_roundsTo_ct_q {ct q r0 : ℝ}
    (hct0 : 0 < ct) (hct1 : ct < 1) (hq : 0 < q) (hr0 : 0 < r0) :
    roundCount ct q r0 - 1 ≤ roundsTo ct r0 (ct * q) := by
  unfold roundCount
  simp only [Nat.add_sub_cancel]
  cases hI : roundsTo ct (max r0 q) q with
  | zero => exact Nat.zero_le _
  | succ m =>
    have hq_lt_0 : q < ct ^ 0 * max r0 q :=
      roundsTo_min hct0 hct1 hq (by rw [hI]; omega)
    have hqr0 : q < r0 := by
      simp only [pow_zero, one_mul] at hq_lt_0
      rcases le_or_gt r0 q with hle | hgt
      · rw [max_eq_right hle] at hq_lt_0; linarith
      · exact hgt
    have hmax : max r0 q = r0 := max_eq_left hqr0.le
    have hlt_m : q < ct ^ m * r0 := by
      have := roundsTo_min (r1 := max r0 q) hct0 hct1 hq (by rw [hI]; omega : m < roundsTo ct (max r0 q) q)
      rwa [hmax] at this
    by_contra hlt
    push Not at hlt
    have hk : roundsTo ct r0 (ct * q) ≤ m := Nat.lt_succ_iff.1 hlt
    have hspec := roundsTo_spec (r1 := r0) hct0 hct1 (mul_pos hct0 hq)
    have hpow : ct ^ m ≤ ct ^ roundsTo ct r0 (ct * q) :=
      pow_le_pow_of_le_one hct0.le hct1.le hk
    have h2 : ct ^ m * r0 ≤ ct ^ roundsTo ct r0 (ct * q) * r0 :=
      mul_le_mul_of_nonneg_right hpow hr0.le
    have h3 : ct * q < ct * (ct ^ m * r0) := mul_lt_mul_of_pos_left hlt_m hct0
    have h4 : ct * (ct ^ m * r0) ≤ ct ^ m * r0 := by
      have : 0 ≤ ct ^ m * r0 := by positivity
      nlinarith
    linarith

/-- Budgeted reachability invariant at radius `r` and error budget `e`: for every round count
`k ≤ roundsTo ct r0 r`, the `k`-step recursion `Reach` with clamped contraction `clampStep q ct`
starting from `(max r0 q, S0)` has success probability at least `1 - (k + 2) * ε0`, and the
accumulated budget `(roundsTo ct r0 r + 2) * ε0` is at most `e`. -/
def GoodX {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P}
    (sys : RoundSys X) (ct r0 ε0 : ℝ) (S0 : U11M3.Sampler X) (r e : ℝ) : Prop :=
  (∀ k ≤ roundsTo ct r0 r,
    1 - ((k : ℝ) + 2) * ε0 ≤
      Reach sys (clampStep (P.q : ℝ) ct) k (max r0 (P.q : ℝ)) S0) ∧
  ((roundsTo ct r0 r : ℝ) + 2) * ε0 ≤ e

lemma goodX_mono {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P}
    {sys : RoundSys X} {ct r0 ε0 : ℝ} {S0 : U11M3.Sampler X}
    (hct0 : 0 < ct) (hct1 : ct < 1) (hε0 : 0 ≤ ε0)
    {r r' e : ℝ} (hr : 0 < r) (hrr : r ≤ r')
    (hG : GoodX sys ct r0 ε0 S0 r e) :
    GoodX sys ct r0 ε0 S0 r' e := by
  have hle : roundsTo ct r0 r' ≤ roundsTo ct r0 r := roundsTo_anti hct0 hct1 hr hrr
  refine ⟨fun k hk => hG.1 k (hk.trans hle), ?_⟩
  have hcast : (roundsTo ct r0 r' : ℝ) ≤ (roundsTo ct r0 r : ℝ) := by exact_mod_cast hle
  have h2 := hG.2
  nlinarith

lemma goodX_init {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P}
    {sys : RoundSys X} {ct r0 hi ε0 : ℝ} {N : ℕ} {S0 : U11M3.Sampler X}
    (hq : (0 : ℝ) < P.q) (hε0 : 0 ≤ ε0)
    (hS0 : U11M3.Accurate X S0 (r0 / (P.q : ℝ)) hi N)
    (hR1 : I_R1 sys (fun r => ct * r) (P.q : ℝ) hi N ε0)
    (hR2 : I_R2 sys ε0)
    (hC197 : I_C197 sys ε0) :
    GoodX sys ct r0 ε0 S0 r0 (2 * ε0) := by
  have hz : roundsTo ct r0 r0 = 0 := roundsTo_eq_zero le_rfl
  refine ⟨?_, ?_⟩
  · intro k hk
    rw [hz] at hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    have hR1c := I_R1_clampStep hq hR1
    have hS1 : U11M3.Accurate X S0 (max r0 (P.q : ℝ) / (P.q : ℝ)) hi N :=
      accurate_mono_lo (div_le_div_of_nonneg_right (le_max_left _ _) hq.le) hS0
    exact reach_ge sys (clampStep (P.q : ℝ) ct) hε0 hR1c hR2 hC197 0 (max r0 (P.q : ℝ)) S0
      (fun m _ => clampStep_iterate_ge_q (le_max_right _ _) m) hS1
  · rw [hz]; simp

/-! ## Project-shape one-round step `prop22Fl_RW` and iteration assembly -/

/-- Project-shape one-round step: for `r ≥ q` with `1 / sw C1 (kappa Ce P) P (r / q) ≤ r / √2`,
the budgeted reachability invariant `GoodX` advances from `(r, e)` to
`(1 / sw C1 (kappa Ce P) P (r / q), e + ε0)`. -/
theorem prop22Fl_RW {c : ℕ} {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P}
    {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce) (hc : MlweC.Cond c P)
    (sys : RoundSys X) {r0 hi ε0 : ℝ} {N : ℕ} (S0 : U11M3.Sampler X)
    (hε0 : 0 ≤ ε0)
    (hS0 : U11M3.Accurate X S0 (r0 / (P.q : ℝ)) hi N)
    (hR1 : I_R1 sys (fun r => 1 / MlweC.sw C1 (MlweC.kappa Ce P) P (r / (P.q : ℝ)))
      (P.q : ℝ) hi N ε0)
    (hR2 : I_R2 sys ε0)
    (hC197 : I_C197 sys ε0)
    {r e : ℝ} (hqr : (P.q : ℝ) ≤ r)
    (hcontr : 1 / MlweC.sw C1 (MlweC.kappa Ce P) P (r / (P.q : ℝ)) ≤ r / Real.sqrt 2)
    (hGood : GoodX sys (MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ))
      r0 ε0 S0 r e) :
    GoodX sys (MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ)) r0 ε0 S0
      (1 / MlweC.sw C1 (MlweC.kappa Ce P) P (r / (P.q : ℝ))) (e + ε0) := by
  have hb := hc.2.2
  have hα : 0 < P.α := hb.2.2.2.2.2.2.1
  have hq2 : 2 ≤ P.q := hb.2.2.2.1
  have hn2 : (2 : ℝ) ≤ P.n := by exact_mod_cast hb.2.2.2.2.1
  have hq : (0 : ℝ) < P.q := by positivity
  have hn : (0 : ℝ) < P.n := by linarith
  have hκ : 0 < MlweC.kappa Ce P := MlweC.kappa_pos hb hCe
  set ct := MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ) with hct
  have hct0 : 0 < ct := by rw [hct]; unfold MlweB.contr; positivity
  have hrpos : 0 < r := lt_of_lt_of_le hq hqr
  have hinv : 1 / MlweC.sw C1 (MlweC.kappa Ce P) P (r / (P.q : ℝ)) = ct * r :=
    MlweG.inv_sw_eq_contr hα hq2 r
  rw [hinv] at hcontr ⊢
  have hctle : ct ≤ 1 / Real.sqrt 2 := by
    have h1 : ct * r ≤ (1 / Real.sqrt 2) * r := by
      calc ct * r ≤ r / Real.sqrt 2 := hcontr
        _ = (1 / Real.sqrt 2) * r := by ring
    exact le_of_mul_le_mul_right h1 hrpos
  have hct1 : ct < 1 := lt_one_of_le_inv_sqrt_two hctle
  have hstep_le : roundsTo ct r0 (ct * r) ≤ roundsTo ct r0 r + 1 :=
    roundsTo_mul_le hct0 hct1 hrpos
  have hfun : (fun u : ℝ => 1 / MlweC.sw C1 (MlweC.kappa Ce P) P (u / (P.q : ℝ))) =
      (fun u : ℝ => ct * u) := funext (MlweG.inv_sw_eq_contr hα hq2)
  rw [hfun] at hR1
  have hR1c := I_R1_clampStep hq hR1
  have hS1 : U11M3.Accurate X S0 (max r0 (P.q : ℝ) / (P.q : ℝ)) hi N :=
    accurate_mono_lo (div_le_div_of_nonneg_right (le_max_left _ _) hq.le) hS0
  refine ⟨?_, ?_⟩
  · intro k hk
    rcases le_or_gt k (roundsTo ct r0 r) with hle | _
    · exact hGood.1 k hle
    · exact reach_ge sys (clampStep (P.q : ℝ) ct) hε0 hR1c hR2 hC197 k (max r0 (P.q : ℝ)) S0
        (fun m _ => clampStep_iterate_ge_q (le_max_right _ _) m) hS1
  · have hcast : (roundsTo ct r0 (ct * r) : ℝ) ≤ (roundsTo ct r0 r : ℝ) + 1 := by
      exact_mod_cast hstep_le
    have h2 := hGood.2
    nlinarith

/-- Full `l`-round iteration bound via `U11M4.iter_floor_budget` and `U11M4.budget_le`:
for `ε0 = ε1 / (4 * l)` with `l = roundCount ct q r0`, there is a unique round count `l ≥ 1`
such that `l - 1` is the least power with `ct ^ (l - 1) * max r0 q ≤ q`, the final round runs
at radius `q`, and the success probability `Reach` is at least `1 - (l + 2) * ε0 ≥ 1 - ε1`. -/
theorem iterate_budget_success {c : ℕ} {P : MlweC.Par} [NeZero P.N] {X : U11M3.ModLat P}
    {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce) (hc : MlweC.Cond c P)
    (hR : MlweC.RoundOK C1 (MlweC.kappa Ce P) P)
    (sys : RoundSys X) {r0 hi ε1 ε0 : ℝ} {N : ℕ} (S0 : U11M3.Sampler X)
    (hr0 : 0 < r0) (hε1 : 0 ≤ ε1)
    (hε0_def : ε0 = ε1 / (4 * (roundCount
      (MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ)) (P.q : ℝ) r0 : ℝ)))
    (hS0 : U11M3.Accurate X S0 (r0 / (P.q : ℝ)) hi N)
    (hR1 : I_R1 sys (fun r => 1 / MlweC.sw C1 (MlweC.kappa Ce P) P (r / (P.q : ℝ)))
      (P.q : ℝ) hi N ε0)
    (hR2 : I_R2 sys ε0)
    (hC197 : I_C197 sys ε0) :
    let ct := MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ)
    ∃ l : ℕ, 1 ≤ l ∧
      ct ^ (l - 1) * max r0 (P.q : ℝ) ≤ (P.q : ℝ) ∧
      (∀ j : ℕ, j < l - 1 → (P.q : ℝ) < ct ^ j * max r0 (P.q : ℝ)) ∧
      (clampStep (P.q : ℝ) ct)^[l - 1] (max r0 (P.q : ℝ)) = (P.q : ℝ) ∧
      1 - ((l : ℝ) + 2) * ε0 ≤
        Reach sys (clampStep (P.q : ℝ) ct) (l - 1) (max r0 (P.q : ℝ)) S0 ∧
      1 - ε1 ≤
        Reach sys (clampStep (P.q : ℝ) ct) (l - 1) (max r0 (P.q : ℝ)) S0 := by
  intro ct
  have hb := hc.2.2
  have hα : 0 < P.α := hb.2.2.2.2.2.2.1
  have hq2 : 2 ≤ P.q := hb.2.2.2.1
  have hn2 : (2 : ℝ) ≤ P.n := by exact_mod_cast hb.2.2.2.2.1
  have hq : (0 : ℝ) < P.q := by positivity
  have hn : (0 : ℝ) < P.n := by linarith
  have hκ : 0 < MlweC.kappa Ce P := MlweC.kappa_pos hb hCe
  have hct0 : 0 < ct := by dsimp only [ct]; unfold MlweB.contr; positivity
  have hctle : ct ≤ 1 / Real.sqrt 2 := by
    have := hR 1 one_pos
    rw [MlweG.inv_sw_eq_contr hα hq2] at this
    simpa using this
  have hct1 : ct < 1 := lt_one_of_le_inv_sqrt_two hctle
  have hrc_pos : (0 : ℝ) < (roundCount ct (P.q : ℝ) r0 : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (roundCount_pos ct (P.q : ℝ) r0))
  have hε0 : 0 ≤ ε0 := by rw [hε0_def]; positivity
  have hfun : (fun u : ℝ => 1 / MlweC.sw C1 (MlweC.kappa Ce P) P (u / (P.q : ℝ))) =
      (fun u : ℝ => ct * u) := funext (MlweG.inv_sw_eq_contr hα hq2)
  have hR1' : I_R1 sys (fun u => ct * u) (P.q : ℝ) hi N ε0 := by rwa [hfun] at hR1
  obtain ⟨l, hl1, hle, hmin, hfin⟩ :=
    U11M4.iter_floor_budget (ι := Unit) (Good := fun _ r e => GoodX sys ct r0 ε0 S0 r e)
      hct0 hctle hq hr0
      (fun _ _ _ _ hr hrr hG => goodX_mono hct0 hct1 hε0 hr hrr hG)
      (fun _ r e hqr hG => by
        have hrpos : 0 < r := lt_of_lt_of_le hq hqr
        have hinv := MlweG.inv_sw_eq_contr (C1 := C1) (κ := MlweC.kappa Ce P) hα hq2 r
        have hstep := prop22Fl_RW hC1 hCe hc sys S0 hε0 hS0 hR1 hR2 hC197 hqr (hR r hrpos) hG
        rwa [hinv] at hstep)
      (fun _ => goodX_init hq hε0 hS0 hR1' hR2 hC197)
  have hl_eq : l = roundCount ct (P.q : ℝ) r0 :=
    roundCount_eq_of_spec hct0 hct1 hq hl1 hle hmin
  have hrad_last : (clampStep (P.q : ℝ) ct)^[l - 1] (max r0 (P.q : ℝ)) = (P.q : ℝ) := by
    rw [clampStep_iterate_eq hct0.le hct1.le hq.le (le_max_right _ _)]
    exact max_eq_left hle
  have hpred_le : l - 1 ≤ roundsTo ct r0 (ct * (P.q : ℝ)) := by
    rw [hl_eq]
    exact pred_roundCount_le_roundsTo_ct_q hct0 hct1 hq hr0
  have hreach_pred := (hfin ()).1 (l - 1) hpred_le
  have hreach_l :
      1 - ((l : ℝ) + 2) * ε0 ≤
        Reach sys (clampStep (P.q : ℝ) ct) (l - 1) (max r0 (P.q : ℝ)) S0 := by
    have hcast : ((l - 1 : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.sub_le l 1
    nlinarith
  have hbud : ((l : ℝ) + 2) * ε0 ≤ ε1 :=
    U11M4.budget_le hl1 hε1 (by rw [hl_eq]; exact hε0_def)
  exact ⟨l, hl1, hle, hmin, hrad_last, hreach_l, by linarith⟩

/-! ## Packaging into `MlweC.IterCore` and `MlweC.Thm5aStmt` -/

/-- Budgeted analogue of `U11M4.iterCore_pointwise`: combines `I_Prop22FlBudget` with
`U11M4.iter_floor_budget` to yield `MlweC.IterCore`. -/
theorem iterCore_of_budget.{u} {ι : ℕ → MlweC.Par → Type u} {Red : ℕ → MlweC.Par → ℝ → Prop}
    {Good : ∀ c P, ι c P → ℝ → ℝ → Prop}
    {r0 ε0 : ∀ c P, ι c P → ℝ} {C1 Ce : ℝ}
    (hC1 : 0 < C1) (hCe : 0 < Ce)
    (hr0 : ∀ c P i, MlweC.Cond c P → 0 < r0 c P i)
    (hmono : ∀ c P i r r' e, MlweC.Cond c P → MlweC.RoundOK C1 (MlweC.kappa Ce P) P →
      0 < r → r ≤ r' → Good c P i r e → Good c P i r' e)
    (hinit : ∀ c P i, MlweC.Cond c P → Good c P i (r0 c P i) (2 * ε0 c P i))
    (hstep : I_Prop22FlBudget Good ε0 C1 Ce)
    (hlink : ∀ c P, MlweC.Cond c P → MlweC.RoundOK C1 (MlweC.kappa Ce P) P →
      (∀ i, ∃ l : ℕ, 1 ≤ l ∧
        MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ) ^ (l - 1) *
          max (r0 c P i) (P.q : ℝ) ≤ (P.q : ℝ) ∧
        (∀ j : ℕ, j < l - 1 → (P.q : ℝ) <
          MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ) ^ j *
            max (r0 c P i) (P.q : ℝ)) ∧
        Good c P i (MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ) * (P.q : ℝ))
          (((l : ℝ) + 2) * ε0 c P i)) →
      Red c P (Real.sqrt (2 * (P.n : ℝ)) * (1 / MlweC.sw C1 (MlweC.kappa Ce P) P 1))) :
    MlweC.IterCore Red C1 Ce := by
  intro c P hc hR
  have hb := hc.2.2
  have hα : 0 < P.α := hb.2.2.2.2.2.2.1
  have hq2 : 2 ≤ P.q := hb.2.2.2.1
  have hn2 : (2 : ℝ) ≤ P.n := by exact_mod_cast hb.2.2.2.2.1
  have hq : (0 : ℝ) < P.q := by positivity
  have hn : (0 : ℝ) < P.n := by linarith
  have hκ : 0 < MlweC.kappa Ce P := MlweC.kappa_pos hb hCe
  set ct := MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ) with hct
  have hct0 : 0 < ct := by rw [hct]; unfold MlweB.contr; positivity
  have hctle : ct ≤ 1 / Real.sqrt 2 := by
    have := hR 1 one_pos
    rw [MlweG.inv_sw_eq_contr hα hq2] at this
    simpa [hct] using this
  apply hlink c P hc hR
  intro i
  obtain ⟨l, hl1, hle, hmin, hfin⟩ :=
    U11M4.iter_floor_budget (ι := Unit) (Good := fun _ r e => Good c P i r e)
      hct0 hctle hq (hr0 c P i hc)
      (fun _ r r' e hr hrr hG => hmono c P i r r' e hc hR hr hrr hG)
      (fun _ r e hqr hG => by
        have hrpos : 0 < r := lt_of_lt_of_le hq hqr
        have hinv := MlweG.inv_sw_eq_contr (C1 := C1) (κ := MlweC.kappa Ce P) hα hq2 r
        have hst := hstep c P i r e hc hqr (hR r hrpos) hG
        rwa [hinv] at hst)
      (fun _ => hinit c P i hc)
  exact ⟨l, hl1, hle, hmin, hfin ()⟩

/-- A complete one-round reduction instance at conductor `c`, parameters `P`, and constants
`C1, Ce`: a module lattice `X`, an abstract one-round system `sys`, an initial sampler `S0`
accurate on `[r0 / q, hi]` for `N` vectors, a target failure probability `ε1 ≥ 0`, and the
one-round hypotheses `I_R1`, `I_R2`, `I_C197` at per-round error `ε0 = ε1 / (4 * l)`. -/
structure RWInst (C1 Ce : ℝ) (c : ℕ) (P : MlweC.Par) where
  hN : NeZero P.N
  X : @U11M3.ModLat P hN
  sys : @RoundSys P hN X
  S0 : @U11M3.Sampler P hN X
  r0 : ℝ
  hi : ℝ
  N : ℕ
  ε1 : ℝ
  hr0 : 0 < r0
  hε1 : 0 ≤ ε1
  hS0 : @U11M3.Accurate P hN X S0 (r0 / (P.q : ℝ)) hi N
  hR1 : @I_R1 P hN X sys
    (fun r => 1 / MlweC.sw C1 (MlweC.kappa Ce P) P (r / (P.q : ℝ))) (P.q : ℝ) hi N
    (ε1 / (4 * (roundCount (MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ))
      (P.q : ℝ) r0 : ℝ)))
  hR2 : @I_R2 P hN X sys
    (ε1 / (4 * (roundCount (MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ))
      (P.q : ℝ) r0 : ℝ)))
  hC197 : @I_C197 P hN X sys
    (ε1 / (4 * (roundCount (MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ))
      (P.q : ℝ) r0 : ℝ)))

/-- Per-round error budget `ε0 = ε1 / (4 * l)` of an instance `i`. -/
noncomputable def eps0RW (C1 Ce : ℝ) (c : ℕ) (P : MlweC.Par) (i : RWInst C1 Ce c P) : ℝ :=
  i.ε1 / (4 * (roundCount (MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ))
    (P.q : ℝ) i.r0 : ℝ))

/-- Budgeted `Good` predicate for the family `RWInst C1 Ce`. -/
def GoodRWBudget (C1 Ce : ℝ) (c : ℕ) (P : MlweC.Par) (i : RWInst C1 Ce c P) (r e : ℝ) : Prop :=
  letI := i.hN
  GoodX i.sys (MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ))
    i.r0 (eps0RW C1 Ce c P i) i.S0 r e

/-- Unbudgeted pointwise `Good` predicate for `I_Prop22Fl`. -/
def GoodRW (C1 Ce : ℝ) (c : ℕ) (P : MlweC.Par) (i : RWInst C1 Ce c P) (r : ℝ) : Prop :=
  letI := i.hN
  let ct := MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ)
  GoodX i.sys ct i.r0 (eps0RW C1 Ce c P i) i.S0 r
    (((roundsTo ct i.r0 r : ℝ) + 2) * eps0RW C1 Ce c P i)

/-- Reduction predicate for the round-system family: for every instance `i`, the `(l - 1)`-step
recursion `Reach` achieves success probability at least `1 - i.ε1`, and the final output factor
`√(2 n) / sw C1 (kappa Ce P) P 1` is at most `F`. -/
def RedRW (C1 Ce : ℝ) (c : ℕ) (P : MlweC.Par) (F : ℝ) : Prop :=
  ∀ i : RWInst C1 Ce c P,
    letI := i.hN
    let ct := MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ)
    let l := roundCount ct (P.q : ℝ) i.r0
    1 - i.ε1 ≤
      Reach i.sys (clampStep (P.q : ℝ) ct) (l - 1) (max i.r0 (P.q : ℝ)) i.S0 ∧
    Real.sqrt (2 * (P.n : ℝ)) * (1 / MlweC.sw C1 (MlweC.kappa Ce P) P 1) ≤ F

lemma eps0RW_nonneg (C1 Ce : ℝ) (c : ℕ) (P : MlweC.Par) (i : RWInst C1 Ce c P) :
    0 ≤ eps0RW C1 Ce c P i := by
  unfold eps0RW
  have hrc : (0 : ℝ) < (roundCount (MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ))
      (P.q : ℝ) i.r0 : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (roundCount_pos _ _ _))
  have := i.hε1
  positivity

/-- `I_Prop22FlBudget` holds for `GoodRWBudget` via `prop22Fl_RW`. -/
theorem prop22Fl_RW_budget {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce) :
    I_Prop22FlBudget (GoodRWBudget C1 Ce) (eps0RW C1 Ce) C1 Ce := by
  intro c P i r e hc hqr hcontr hGood
  let := i.hN
  exact prop22Fl_RW hC1 hCe hc i.sys i.S0 (eps0RW_nonneg C1 Ce c P i)
    i.hS0 i.hR1 i.hR2 i.hC197 hqr hcontr hGood

/-- `I_Prop22Fl` holds for `GoodRW` via `prop22Fl_RW`. -/
theorem prop22Fl_RW_iface {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce) :
    I_Prop22Fl (GoodRW C1 Ce) C1 Ce := by
  intro c P i r hc hqr hcontr hGood
  let := i.hN
  have hstep := prop22Fl_RW hC1 hCe hc i.sys i.S0 (eps0RW_nonneg C1 Ce c P i)
    i.hS0 i.hR1 i.hR2 i.hC197 hqr hcontr hGood
  exact ⟨hstep.1, le_rfl⟩

/-- `RedRW C1 Ce` is monotone in the factor `F`. -/
theorem monoRed_RW (C1 Ce : ℝ) : MlweC.MonoRed (RedRW C1 Ce) := by
  intro c P F F' hFF hRed i
  exact ⟨(hRed i).1, (hRed i).2.trans hFF⟩

/-- `MlweC.IterCore` for `RedRW C1 Ce`, assembled from `prop22Fl_RW_budget` via
`iterCore_of_budget` and `U11M4.budget_le`. -/
theorem iterCore_RW {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce) :
    MlweC.IterCore (RedRW C1 Ce) C1 Ce := by
  refine iterCore_of_budget (Good := GoodRWBudget C1 Ce) (r0 := fun _ _ i => i.r0)
    (ε0 := eps0RW C1 Ce) hC1 hCe
    (fun _ _ i _ => i.hr0) ?_ ?_ (prop22Fl_RW_budget hC1 hCe) ?_
  · intro c P i r r' e hc hR hr hrr hG
    let := i.hN
    have hb := hc.2.2
    have hα : 0 < P.α := hb.2.2.2.2.2.2.1
    have hq2 : 2 ≤ P.q := hb.2.2.2.1
    have hn2 : (2 : ℝ) ≤ P.n := by exact_mod_cast hb.2.2.2.2.1
    have hq : (0 : ℝ) < P.q := by positivity
    have hn : (0 : ℝ) < P.n := by linarith
    have hκ : 0 < MlweC.kappa Ce P := MlweC.kappa_pos hb hCe
    set ct := MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ) with hct
    have hct0 : 0 < ct := by rw [hct]; unfold MlweB.contr; positivity
    have hctle : ct ≤ 1 / Real.sqrt 2 := by
      have := hR 1 one_pos
      rw [MlweG.inv_sw_eq_contr hα hq2] at this
      simpa [hct] using this
    exact goodX_mono hct0 (lt_one_of_le_inv_sqrt_two hctle) (eps0RW_nonneg C1 Ce c P i) hr hrr hG
  · intro c P i hc
    let := i.hN
    have hb := hc.2.2
    have hα : 0 < P.α := hb.2.2.2.2.2.2.1
    have hq2 : 2 ≤ P.q := hb.2.2.2.1
    have hq : (0 : ℝ) < P.q := by positivity
    have hfun : (fun u : ℝ => 1 / MlweC.sw C1 (MlweC.kappa Ce P) P (u / (P.q : ℝ))) =
        (fun u : ℝ => MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ) * u) :=
      funext (MlweG.inv_sw_eq_contr hα hq2)
    have hR1' := i.hR1
    rw [hfun] at hR1'
    exact goodX_init hq (eps0RW_nonneg C1 Ce c P i) i.hS0 hR1' i.hR2 i.hC197
  · intro c P hc hR hall i
    let := i.hN
    have hb := hc.2.2
    have hα : 0 < P.α := hb.2.2.2.2.2.2.1
    have hq2 : 2 ≤ P.q := hb.2.2.2.1
    have hn2 : (2 : ℝ) ≤ P.n := by exact_mod_cast hb.2.2.2.2.1
    have hq : (0 : ℝ) < P.q := by positivity
    have hn : (0 : ℝ) < P.n := by linarith
    have hκ : 0 < MlweC.kappa Ce P := MlweC.kappa_pos hb hCe
    set ct := MlweB.contr C1 (P.n : ℝ) (MlweC.kappa Ce P) P.α (P.q : ℝ) with hct
    have hct0 : 0 < ct := by rw [hct]; unfold MlweB.contr; positivity
    have hctle : ct ≤ 1 / Real.sqrt 2 := by
      have := hR 1 one_pos
      rw [MlweG.inv_sw_eq_contr hα hq2] at this
      simpa [hct] using this
    have hct1 : ct < 1 := lt_one_of_le_inv_sqrt_two hctle
    obtain ⟨l, hl1, hle, hmin, hfin⟩ := hall i
    have hl_eq : l = roundCount ct (P.q : ℝ) i.r0 :=
      roundCount_eq_of_spec hct0 hct1 hq hl1 hle hmin
    have hpred_le : l - 1 ≤ roundsTo ct i.r0 (ct * (P.q : ℝ)) := by
      rw [hl_eq]
      exact pred_roundCount_le_roundsTo_ct_q hct0 hct1 hq i.hr0
    have hreach_pred := hfin.1 (l - 1) hpred_le
    have hε0 := eps0RW_nonneg C1 Ce c P i
    have hreach_l :
        1 - ((l : ℝ) + 2) * eps0RW C1 Ce c P i ≤
          Reach i.sys (clampStep (P.q : ℝ) ct) (l - 1) (max i.r0 (P.q : ℝ)) i.S0 := by
      have hcast : ((l - 1 : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.sub_le l 1
      nlinarith
    have hbud : ((l : ℝ) + 2) * eps0RW C1 Ce c P i ≤ i.ε1 :=
      U11M4.budget_le hl1 i.hε1 (by unfold eps0RW; rw [← hct, ← hl_eq])
    refine ⟨?_, le_rfl⟩
    rw [← hl_eq]
    linarith

/-- `MlweC.Thm5aStmt` for `RedRW C1 Ce`, obtained directly from `iterCore_RW` and
`MlweC.thm5a_of_core`. -/
theorem thm5a_RW {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce) :
    MlweC.Thm5aStmt (RedRW C1 Ce) :=
  MlweC.thm5a_of_core (monoRed_RW C1 Ce) hC1 hCe (iterCore_RW hC1 hCe)

end U11N9
