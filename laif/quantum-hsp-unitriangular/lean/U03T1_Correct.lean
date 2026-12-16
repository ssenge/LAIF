import Mathlib
import U03T1_Alg

/-!
# Correctness of the stages
-/

namespace UnitriHSP
open U03T1
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

attribute [local instance] Classical.propDecidable

theorem closure_append (a b : List (U4 p)) :
    Subgroup.closure {x | x ∈ a ++ b} = Subgroup.closure {x | x ∈ a} ⊔ Subgroup.closure {x | x ∈ b} := by
  rw [← Subgroup.closure_union]
  congr 1
  ext x
  simp

/-- The output generates `H`. -/
def GoodOut (H : Subgroup (U4 p)) (L : List (U4 p)) : Prop := Subgroup.closure {x | x ∈ L} = H

theorem good_append {H K : Subgroup (U4 p)} {gens L : List (U4 p)}
    (hg : Subgroup.closure {x | x ∈ gens} = K) (hKH : K ≤ H) (hL : ∀ x ∈ L, x ∈ H)
    (hc : H ≤ K ⊔ Subgroup.closure {x | x ∈ L}) : GoodOut H (gens ++ L) := by
  unfold GoodOut
  rw [closure_append, hg]
  refine le_antisymm (sup_le hKH ((Subgroup.closure_le _).mpr fun x hx => hL x hx)) hc

theorem good_append_sound {H K : Subgroup (U4 p)} {gens L : List (U4 p)}
    (hg : Subgroup.closure {x | x ∈ gens} = K) (hKH : K = H) (hL : ∀ x ∈ L, x ∈ H) :
    GoodOut H (gens ++ L) :=
  good_append hg hKH.le hL (by rw [← hKH]; exact le_sup_left)

/-- Every output of the solver lies in `H ∩ Ψ(G)`, with certainty. -/
theorem solveL_sure {u w : ZMod p} {f : U4 p → (Fin m → Bool)} {H : Subgroup (U4 p)} (hf : Hides f H)
    (W : (Gd p u w → Fin m → Bool) → Box (List (Gd p u w))) (uu : ℕ) (Ψ : Gd p u w →* U4 p) :
    (solveL W uu f Ψ).pr (fun L => ∀ x ∈ L, x ∈ H ⊓ Ψ.range) = 1 := by
  unfold solveL solve
  rw [Law.pr_map]
  refine Law.pr_one_of_forall _ _ fun t x hx => ?_
  simp only [List.mem_append] at hx
  rcases hx with (hx | hx) | hx <;> exact passed_sound hf Ψ uu _ x hx

theorem solveL_sure_H {u w : ZMod p} {f : U4 p → (Fin m → Bool)} {H : Subgroup (U4 p)} (hf : Hides f H)
    (W : (Gd p u w → Fin m → Bool) → Box (List (Gd p u w))) (uu : ℕ) (Ψ : Gd p u w →* U4 p) :
    (solveL W uu f Ψ).pr (fun L => ∀ x ∈ L, x ∈ H) = 1 := by
  refine le_antisymm (Law.pr_le_one _ _) ?_
  rw [← solveL_sure hf W uu Ψ]
  exact Law.pr_mono _ fun L hL x hx => (hL x hx).1

/-- If `H ∩ Ψ(G) ≤ K`, no element outside `K` is ever found. -/
theorem solveL_noescape {u w : ZMod p} {f : U4 p → (Fin m → Bool)} {H K : Subgroup (U4 p)}
    (hf : Hides f H) (W : (Gd p u w → Fin m → Bool) → Box (List (Gd p u w))) (uu : ℕ)
    (Ψ : Gd p u w →* U4 p) (hr : H ⊓ Ψ.range ≤ K) :
    (solveL W uu f Ψ).pr (fun L => ¬ Escapes K L) = 1 := by
  refine le_antisymm (Law.pr_le_one _ _) ?_
  rw [← solveL_sure hf W uu Ψ]
  refine Law.pr_mono _ fun L hL => ?_
  rintro ⟨x, hx, hxK⟩
  exact hxK (hr (hL x hx))

/-- One solve at a direction containing `H` finds an element outside `K` and generates `H`. -/
theorem solveL_axis_good {u w : ZMod p} {f : U4 p → (Fin m → Bool)} {H K : Subgroup (U4 p)}
    (hf : Hides f H) {W : (Gd p u w → Fin m → Bool) → Box (List (Gd p u w))} {uu : ℕ}
    (hW : SolverSpec (fun g => (W g).law) uu) (Ψ : Gd p u w →* U4 p) (hH : H ≤ Ψ.range)
    (hnot : ¬ H ≤ K) :
    26 / 27 ≤ (solveL W uu f Ψ).pr
      (fun L => Escapes K L ∧ (∀ x ∈ L, x ∈ H) ∧ H ≤ Subgroup.closure {x | x ∈ L}) := by
  have h := solve_correct hf hW Ψ
  refine h.trans (Law.pr_mono _ ?_)
  rintro L ⟨hs, hc⟩
  rw [inf_eq_left.mpr hH] at hs hc
  refine ⟨?_, hs, hc.ge⟩
  by_contra hno
  apply hnot
  rw [← hc]
  refine (Subgroup.closure_le _).mpr fun x hx => ?_
  by_contra hxK
  exact hno ⟨x, hx, hxK⟩

/-- Hypotheses on the primitives: the three solvers, the search and the cap. -/
structure PrimsSpec (P : Prims p m) (C : ℝ) : Prop where
  w10 : SolverSpec (fun g => (P.W10 g).law) P.uu
  w01 : SolverSpec (fun g => (P.W01 g).law) P.uu
  w11 : SolverSpec (fun g => (P.W11 g).law) P.uu
  hC : 1 ≤ C
  qs : ∀ (n : ℕ) (hn : NeZero n) (w : Fin n → ℝ), (∀ i, 0 ≤ w i ∧ w i ≤ 1) → 0 < (∑ i, w i) / n →
    (P.qs n hn w).avg (fun z => (z.1 : ℝ)) ≤ C / Real.sqrt ((∑ i, w i) / n) ∧
    (P.qs n hn w).pr (fun z => w z.2 = 0) = 0
  cap : 10 * (C * Real.sqrt (27 * p / 13)) ≤ P.cap

variable {P : Prims p m} {C : ℝ}

theorem stage1b_axis {f : U4 p → (Fin m → Bool)} {H K : Subgroup (U4 p)} {gens : List (U4 p)}
    (hf : Hides f H) (hs : PrimsSpec P C) (hg : Subgroup.closure {x | x ∈ gens} = K) (hKH : K ≤ H)
    (hnot : ¬ H ≤ K) (hH : H ≤ (Gd.ThetaHom 0 1 : Gd p 0 1 →* U4 p).range) :
    26 / 27 ≤ (stage1b P gens K f).pr (GoodOut H) := by
  unfold stage1b
  have := Law.pr_bind_ge (solveL P.W01 P.uu f (Gd.ThetaHom 0 1))
    (fun L => if Escapes K L then Law.pure (gens ++ L) else step2 P gens K f)
    (fun L => Escapes K L ∧ (∀ x ∈ L, x ∈ H) ∧ H ≤ Subgroup.closure {x | x ∈ L}) (GoodOut H)
    (c := 26 / 27) (d := 1) (by norm_num) (solveL_axis_good hf hs.w01 _ hH hnot) ?_ zero_le_one
  · simpa using this
  · rintro L ⟨hE, hs', hc⟩
    simp only [if_pos hE]
    rw [Law.pr_pure_of (good_append hg hKH hs' (le_sup_of_le_right hc))]

theorem stage1a_axis {f : U4 p → (Fin m → Bool)} {H K : Subgroup (U4 p)} {gens : List (U4 p)}
    (hf : Hides f H) (hs : PrimsSpec P C) (hg : Subgroup.closure {x | x ∈ gens} = K) (hKH : K ≤ H)
    (hnot : ¬ H ≤ K) (hH : H ≤ (Gd.ThetaHom 1 0 : Gd p 1 0 →* U4 p).range) :
    26 / 27 ≤ (stage1a P gens K f).pr (GoodOut H) := by
  unfold stage1a
  have := Law.pr_bind_ge (solveL P.W10 P.uu f (Gd.ThetaHom 1 0))
    (fun L => if Escapes K L then Law.pure (gens ++ L) else stage1b P gens K f)
    (fun L => Escapes K L ∧ (∀ x ∈ L, x ∈ H) ∧ H ≤ Subgroup.closure {x | x ∈ L}) (GoodOut H)
    (c := 26 / 27) (d := 1) (by norm_num) (solveL_axis_good hf hs.w10 _ hH hnot) ?_ zero_le_one
  · simpa using this
  · rintro L ⟨hE, hs', hc⟩
    simp only [if_pos hE]
    rw [Law.pr_pure_of (good_append hg hKH hs' (le_sup_of_le_right hc))]

theorem stage1a_via_1b {f : U4 p → (Fin m → Bool)} {H K : Subgroup (U4 p)} {gens : List (U4 p)}
    (hf : Hides f H) (hs : PrimsSpec P C) (hr : H ⊓ (Gd.ThetaHom 1 0 : Gd p 1 0 →* U4 p).range ≤ K)
    {d : ℝ} (hd : 0 ≤ d) (hb : d ≤ (stage1b P gens K f).pr (GoodOut H)) :
    d ≤ (stage1a P gens K f).pr (GoodOut H) := by
  unfold stage1a
  refine Law.pr_bind_sure _ _ (fun L => ¬ Escapes K L) _ (solveL_noescape hf P.W10 P.uu _ hr) ?_ hd
  intro L hL
  simp only [if_neg hL]
  exact hb

theorem stage1b_via_2 {f : U4 p → (Fin m → Bool)} {H K : Subgroup (U4 p)} {gens : List (U4 p)}
    (hf : Hides f H) (hr : H ⊓ (Gd.ThetaHom 0 1 : Gd p 0 1 →* U4 p).range ≤ K)
    {d : ℝ} (hd : 0 ≤ d) (hb : d ≤ (step2 P gens K f).pr (GoodOut H)) :
    d ≤ (stage1b P gens K f).pr (GoodOut H) := by
  unfold stage1b
  refine Law.pr_bind_sure _ _ (fun L => ¬ Escapes K L) _ (solveL_noescape hf P.W01 P.uu _ hr) ?_ hd
  intro L hL
  simp only [if_neg hL]
  exact hb

/-- Case `π(H) = 0`: every output generates `H`. -/
theorem step2_case_zero {f : U4 p → (Fin m → Bool)} {H K : Subgroup (U4 p)} {gens : List (U4 p)}
    (hf : Hides f H) (hg : Subgroup.closure {x | x ∈ gens} = K) (hKH : K = H) :
    1 ≤ (step2 P gens K f).pr (GoodOut H) := by
  unfold step2
  refine Law.pr_bind_sure _ _ (fun _ => True) _ (Law.pr_one_of_forall _ _ fun _ => trivial) ?_ zero_le_one
  intro z _
  by_cases hz : (z.1 : ℝ) ≤ P.cap
  · simp only [if_pos hz]
    rw [Law.pr_map]
    rw [← solveL_sure_H hf P.W11 P.uu (PhiHom (z.2.val : ZMod p))]
    exact Law.pr_mono _ fun L hL => good_append_sound hg hKH hL
  · simp only [if_neg hz]
    rw [Law.pr_pure_of]
    unfold GoodOut
    have := closure_append gens []
    simpa [hg, hKH] using hKH ▸ hg

theorem natCast_ne_zero_of_lt {i : ℕ} (h1 : 1 ≤ i) (h2 : i < p) : ((i : ℕ) : ZMod p) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  exact absurd (Nat.le_of_dvd (by omega) h) (by omega)

theorem pow_ell_bounds (hp : 5 ≤ p) : p ≤ 2 ^ ell p ∧ ((2 ^ ell p : ℕ) : ℝ) < 2 * p := by
  refine ⟨Nat.le_pow_clog (by norm_num) p, ?_⟩
  have h1 := Nat.pow_pred_clog_lt_self (b := 2) (x := p) (by norm_num) (by omega)
  have h2 : 0 < Nat.clog 2 p := Nat.clog_pos (by norm_num) (by omega)
  have h3 : 2 ^ ell p = 2 * 2 ^ (Nat.clog 2 p).pred := by
    unfold ell
    rw [← pow_succ']
    congr 1
    exact (Nat.succ_pred_eq_of_pos h2).symm
  have : 2 ^ ell p < 2 * p := by omega
  exact_mod_cast this

/-- Flag probabilities vanish away from the true direction. -/
theorem wfun_zero {f : U4 p → (Fin m → Bool)} {H K : Subgroup (U4 p)} (hf : Hides f H)
    (r : ZMod p) (hoth : ∀ i : ZMod p, i ≠ r → H ⊓ line i ≤ K) (i : Fin (2 ^ ell p))
    (hi : ¬ (1 ≤ i.val ∧ i.val < p ∧ ((i.val : ℕ) : ZMod p) = r)) :
    wfun P K f i = 0 := by
  unfold wfun flagLaw
  by_cases hv : 1 ≤ i.val ∧ i.val < p
  · rw [if_pos hv, Law.pr_map]
    have hne : ((i.val : ℕ) : ZMod p) ≠ r := fun h => hi ⟨hv.1, hv.2, h⟩
    have h0 := natCast_ne_zero_of_lt hv.1 hv.2
    have hs := solveL_sure hf P.W11 P.uu (PhiHom ((i.val : ℕ) : ZMod p))
    rw [PhiHom_range h0] at hs
    refine le_antisymm ?_ (Law.pr_nonneg _ _)
    have h2 := Law.pr_not (solveL P.W11 P.uu f (PhiHom ((i.val : ℕ) : ZMod p)))
      (fun L => ∀ x ∈ L, x ∈ H ⊓ line ((i.val : ℕ) : ZMod p))
    rw [hs] at h2
    refine le_trans (Law.pr_mono _ ?_) (le_of_eq (by linarith : _ = (0 : ℝ)))
    intro L hL hall
    simp only [decide_eq_true_eq] at hL
    obtain ⟨x, hx, hxK⟩ := hL
    exact hxK (hoth _ hne (hall x hx))
  · rw [if_neg hv]
    exact Law.pr_pure_not (by simp)

/-- Case S: the direction of `H` is the line of slope `r ≠ 0`. -/
theorem step2_good (hp : 5 ≤ p) {f : U4 p → (Fin m → Bool)} {H K : Subgroup (U4 p)} {gens : List (U4 p)}
    (hf : Hides f H) (hs : PrimsSpec P C) (hg : Subgroup.closure {x | x ∈ gens} = K) (hKH : K ≤ H)
    (hnot : ¬ H ≤ K) {r : ZMod p} (hr : r ≠ 0) (hline : H ≤ line r)
    (hoth : ∀ i : ZMod p, i ≠ r → H ⊓ line i ≤ K) :
    86 / 100 ≤ (step2 P gens K f).pr (GoodOut H) := by
  obtain ⟨hnp, hn2⟩ := pow_ell_bounds hp
  set n := 2 ^ ell p with hn
  have hpr : r.val < p := ZMod.val_lt r
  have hrpos : 1 ≤ r.val := Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero r).mpr hr)
  have hcast : ((r.val : ℕ) : ZMod p) = r := ZMod.natCast_zmod_val r
  let istar : Fin n := ⟨r.val, lt_of_lt_of_le hpr hnp⟩
  have hw01 : ∀ i, 0 ≤ wfun P K f i ∧ wfun P K f i ≤ 1 := fun i =>
    ⟨Law.pr_nonneg _ _, Law.pr_le_one _ _⟩
  -- the marked index has large flag probability
  have hstar : 26 / 27 ≤ wfun P K f istar := by
    unfold wfun flagLaw
    simp only [istar]
    rw [if_pos ⟨hrpos, hpr⟩, Law.pr_map, hcast]
    refine le_trans (solveL_axis_good hf hs.w11 (PhiHom r) ?_ hnot) (Law.pr_mono _ ?_)
    · rw [PhiHom_range hr]; exact hline
    · rintro L ⟨hE, _⟩
      simpa using hE
  have hsum : (∑ i, wfun P K f i) = wfun P K f istar := by
    refine Finset.sum_eq_single istar (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ _) h)
    refine wfun_zero hf r hoth i ?_
    rintro ⟨h1, h2, h3⟩
    apply hi
    apply Fin.ext
    simp only [istar]
    have := congrArg ZMod.val h3
    rwa [ZMod.val_natCast_of_lt h2] at this
  have hn0 : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by omega) hnp
  have ha : 26 / 27 / (n : ℝ) ≤ (∑ i, wfun P K f i) / n := by
    rw [hsum]; exact div_le_div_of_nonneg_right hstar hn0.le
  have hapos : 0 < (∑ i, wfun P K f i) / n := lt_of_lt_of_le (by positivity) ha
  obtain ⟨hN, hz⟩ := hs.qs n ⟨pow_ne_zero _ (by norm_num)⟩ (wfun P K f) hw01 hapos
  set a := (∑ i, wfun P K f i) / n with ha_def
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp
  -- a is at least 13 / (27 p)
  have ha2 : 1 ≤ a * (27 * p / 13) := by
    have h1 : (26 / 27 : ℝ) / n ≥ 26 / 27 / (2 * p) := by
      apply div_le_div_of_nonneg_left (by norm_num) hn0 hn2.le
    have h2 : a ≥ 26 / 27 / (2 * p) := h1.trans ha
    have h3 : (26 / 27 / (2 * p) : ℝ) * (27 * p / 13) = 1 := by field_simp; ring
    calc (1 : ℝ) = (26 / 27 / (2 * p) : ℝ) * (27 * p / 13) := h3.symm
      _ ≤ a * (27 * p / 13) := by gcongr
  set E0 : ℝ := C * Real.sqrt (27 * p / 13) with hE0
  have hCpos : 0 < C := lt_of_lt_of_le one_pos hs.hC
  have hsqrt0 : 0 < Real.sqrt (27 * p / 13) := Real.sqrt_pos.mpr (by positivity)
  have hE0pos : 0 < E0 := mul_pos hCpos hsqrt0
  have hEN : (P.qs n ⟨pow_ne_zero _ (by norm_num)⟩ (wfun P K f)).avg (fun z => (z.1 : ℝ)) ≤ E0 := by
    refine hN.trans ?_
    have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr hapos
    rw [div_le_iff₀ hsa, hE0]
    calc C = C * 1 := (mul_one C).symm
      _ ≤ C * Real.sqrt (a * (27 * p / 13)) := by
        gcongr
        exact Real.one_le_sqrt.mpr ha2
      _ = C * Real.sqrt (27 * p / 13) * Real.sqrt a := by
        rw [Real.sqrt_mul hapos.le]; ring
  have hcappos : 0 < P.cap := lt_of_lt_of_le (by positivity) hs.cap
  have hmark : (P.qs n ⟨pow_ne_zero _ (by norm_num)⟩ (wfun P K f)).pr (fun z => P.cap ≤ (z.1 : ℝ)) ≤ 1 / 10 := by
    refine (Law.markov _ (fun z : ℕ × Fin n => (z.1 : ℝ)) (fun z => Nat.cast_nonneg _) hcappos).trans ?_
    rw [div_le_iff₀ hcappos]
    nlinarith [hs.cap]
  have hE : 9 / 10 ≤ (P.qs n ⟨pow_ne_zero _ (by norm_num)⟩ (wfun P K f)).pr (fun z => (wfun P K f z.2 ≠ 0) ∧ (z.1 : ℝ) < P.cap) := by
    have h1 : (P.qs n ⟨pow_ne_zero _ (by norm_num)⟩ (wfun P K f)).pr (fun z => wfun P K f z.2 ≠ 0) = 1 := by
      have := Law.pr_not (P.qs n ⟨pow_ne_zero _ (by norm_num)⟩ (wfun P K f)) (fun z => wfun P K f z.2 = 0)
      rw [hz] at this
      linarith
    refine Law.pr_ge_of_sure _ h1 ?_
    have h2 := Law.pr_not (P.qs n ⟨pow_ne_zero _ (by norm_num)⟩ (wfun P K f)) (fun z => P.cap ≤ (z.1 : ℝ))
    have h3 : (P.qs n ⟨pow_ne_zero _ (by norm_num)⟩ (wfun P K f)).pr (fun z => (z.1 : ℝ) < P.cap) =
        (P.qs n ⟨pow_ne_zero _ (by norm_num)⟩ (wfun P K f)).pr (fun z => ¬ P.cap ≤ (z.1 : ℝ)) :=
      Law.pr_congr _ fun z => by simp
    rw [h3]; linarith
  have key := Law.pr_bind_ge (P.qs n ⟨pow_ne_zero _ (by norm_num)⟩ (wfun P K f)) (fun z =>
      if (z.1 : ℝ) ≤ P.cap then
        (solveL P.W11 P.uu f (PhiHom (z.2.val : ZMod p))).map (fun L => gens ++ L)
      else Law.pure gens)
    (fun z => (wfun P K f z.2 ≠ 0) ∧ (z.1 : ℝ) < P.cap) (GoodOut H)
    (c := 9 / 10) (d := 26 / 27) (by norm_num) hE ?_ (by norm_num)
  · unfold step2
    refine le_trans (by norm_num) key
  · rintro z ⟨hz1, hz2⟩
    simp only [if_pos hz2.le]
    rw [Law.pr_map]
    have hv : 1 ≤ z.2.val ∧ z.2.val < p ∧ ((z.2.val : ℕ) : ZMod p) = r := by
      by_contra hcon
      exact hz1 (wfun_zero hf r hoth z.2 hcon)
    rw [hv.2.2]
    refine le_trans (solveL_axis_good hf hs.w11 (PhiHom r) ?_ hnot) (Law.pr_mono _ ?_)
    · rw [PhiHom_range hr]; exact hline
    · rintro L ⟨_, hsL, hc⟩
      exact good_append hg hKH hsL (le_sup_of_le_right hc)

theorem Fsub_axis_eq {a b : ZMod p} (ha : a ≠ 0) (hb : b = 0) : Fsub (a, b) = Fsub (1, 0) := by
  rw [← Fsub_smul (1, 0) ha]
  congr 1
  ext <;> simp [hb]

theorem Fsub_axis2_eq {a b : ZMod p} (hb : b ≠ 0) (ha : a = 0) : Fsub (a, b) = Fsub (0, 1) := by
  rw [← Fsub_smul (0, 1) hb]
  congr 1
  ext <;> simp [ha]

/-- After a correct stage, the remaining algorithm generates `H` with probability at least `0.86`. -/
theorem stage_good (hp : 5 ≤ p) {f : U4 p → (Fin m → Bool)} {H K : Subgroup (U4 p)} {gens : List (U4 p)}
    (hf : Hides f H) (hs : PrimsSpec P C) (hg : Subgroup.closure {x | x ∈ gens} = K)
    (hK : K = H ⊓ Kgrp p) (himg : (imgH H).ncard ≤ p) :
    86 / 100 ≤ (stage1a P gens K f).pr (GoodOut H) := by
  have hKH : K ≤ H := hK ▸ inf_le_left
  have hr10 : AxisOrDiag (1 : ZMod p) 0 := Or.inl ⟨rfl, rfl⟩
  have hr01 : AxisOrDiag (0 : ZMod p) 1 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  rcases lemma2_direction H himg with hZ | ⟨⟨a, b⟩, hδ0, himgeq, hHF, hnotKg, hothF⟩
  · have hKeq : K = H := by rw [hK]; exact inf_eq_left.mpr hZ
    have hle : ∀ (R : Subgroup (U4 p)), H ⊓ R ≤ K := fun R => inf_le_left.trans hKeq.ge
    exact (by norm_num : (86 / 100 : ℝ) ≤ 1).trans
      (stage1a_via_1b hf hs (hle _) zero_le_one (stage1b_via_2 hf (hle _) zero_le_one
        (step2_case_zero hf hg hKeq)))
  · have hnotK : ¬ H ≤ K := fun h => hnotKg (h.trans (hK ▸ inf_le_right))
    have hrange10 := ThetaHom_range_eq (1 : ZMod p) 0 hr10
    have hrange01 := ThetaHom_range_eq (0 : ZMod p) 1 hr01
    have hKle : ∀ (δ : ZMod p × ZMod p), (¬ ∃ t : ZMod p, (a, b) = t • δ) → H ⊓ Fsub δ ≤ K := by
      intro δ hδ
      rw [hothF δ hδ, hK]
    by_cases hb : b = 0
    · have ha : a ≠ 0 := fun h => hδ0 (by simp [h, hb])
      have hH : H ≤ (Gd.ThetaHom 1 0 : Gd p 1 0 →* U4 p).range := by
        rw [hrange10, ← Fsub_axis_eq ha hb]; exact hHF
      exact (by norm_num : (86 / 100 : ℝ) ≤ 26 / 27).trans (stage1a_axis hf hs hg hKH hnotK hH)
    · have hne10 : ¬ ∃ t : ZMod p, (a, b) = t • ((1 : ZMod p), (0 : ZMod p)) := by
        rintro ⟨t, ht⟩
        apply hb
        have := congrArg Prod.snd ht
        simpa using this
      have hr1 : H ⊓ (Gd.ThetaHom 1 0 : Gd p 1 0 →* U4 p).range ≤ K := by
        rw [hrange10]; exact hKle _ hne10
      by_cases ha : a = 0
      · have hH : H ≤ (Gd.ThetaHom 0 1 : Gd p 0 1 →* U4 p).range := by
          rw [hrange01, ← Fsub_axis2_eq hb ha]; exact hHF
        exact (by norm_num : (86 / 100 : ℝ) ≤ 26 / 27).trans
          (stage1a_via_1b hf hs hr1 (by norm_num) (stage1b_axis hf hs hg hKH hnotK hH))
      · have hne01 : ¬ ∃ t : ZMod p, (a, b) = t • ((0 : ZMod p), (1 : ZMod p)) := by
          rintro ⟨t, ht⟩
          apply ha
          have := congrArg Prod.fst ht
          simpa using this
        have hr2 : H ⊓ (Gd.ThetaHom 0 1 : Gd p 0 1 →* U4 p).range ≤ K := by
          rw [hrange01]; exact hKle _ hne01
        have hr0 : b / a ≠ 0 := div_ne_zero hb ha
        have hFeq : Fsub (a, b) = line (b / a) := by
          rw [← Fsub_one, ← Fsub_smul (1, b / a) ha]
          congr 1
          ext <;> simp [mul_div_cancel₀ _ ha]
        have hline : H ≤ line (b / a) := hFeq ▸ hHF
        have hoth : ∀ i : ZMod p, i ≠ b / a → H ⊓ line i ≤ K := by
          intro i hi
          rw [← Fsub_one]
          refine hKle _ ?_
          rintro ⟨t, ht⟩
          apply hi
          have h1 : a = t * 1 := by simpa using congrArg Prod.fst ht
          have h2 : b = t * i := by simpa using congrArg Prod.snd ht
          rw [eq_div_iff ha]
          rw [mul_one] at h1
          rw [h2, ← h1, mul_comm]
        have hs2 := step2_good hp hf hs hg hKH hnotK hr0 hline hoth
        exact stage1a_via_1b hf hs hr1 (by norm_num) (stage1b_via_2 hf hr2 (by norm_num) hs2)

/-- Bounded error of the whole algorithm: the output generates `H` with probability at least `0.76`. -/
theorem alg_good (hp : 5 ≤ p) {f : U4 p → (Fin m → Bool)} {H : Subgroup (U4 p)} (hf : Hides f H)
    (hs : PrimsSpec P C) (hred : 9 / 10 ≤ (P.red f).law.pr (RedCorrect H)) :
    76 / 100 ≤ (algLaw P f).pr (GoodOut H) := by
  have key := Law.pr_bind_ge (P.red f).law (fun s : RedOut p =>
      match s with
      | .done L => Law.pure L
      | .cyc => stage1a P [] ⊥ f
      | .pair h1 => stage1a P [h1] (Subgroup.zpowers h1) f)
    (RedCorrect H) (GoodOut H) (c := 9 / 10) (d := 86 / 100) (by norm_num) hred ?_ (by norm_num)
  · unfold algLaw
    refine le_trans (by norm_num) key
  · intro s hsc
    cases s with
    | done L =>
      simp only
      rw [Law.pr_pure_of (show GoodOut H L from hsc)]
      norm_num
    | cyc =>
      simp only
      obtain ⟨hK, hcard⟩ := hsc
      refine stage_good hp hf hs (by simp) hK.symm (img_card_cyc H hK hcard)
    | pair h1 =>
      simp only
      obtain ⟨_, _, _, hne, hK, hcard⟩ := hsc
      refine stage_good hp hf hs ?_ hK.symm (img_card_pair hp H hne hK hcard)
      rw [Subgroup.zpowers_eq_closure]
      congr 1
      ext x; simp

end UnitriHSP
