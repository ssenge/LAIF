import Mathlib
import U05X_Wire
import U05CM_Main

/-!
# Corollary 2 with the accounting of the extraction by the interval product with the diagonal left out

The cost of a run, `mainCostFixed`, is `U05C2.mainCost` with the cost of every call of the splitting recursion
replaced by `callCostFixed`: the preparatory step by the count of modular compositions of the preparatory step
(`U05W.compCount`), and the interval product by its number of ring operations. The bound of Corollary 2,
including the exponent `5/4` for `α = β = 1/3`, holds for this cost under the cited cost statements `Cited P`
alone.
-/

universe u

namespace U05X
open U05C2 Filter Topology Polynomial

section
variable {P : Prims} (U : UData P) {α β : ℝ} {prep : ℕ → ℕ → ℝ} (D : DivisorData α β prep)
variable {K : Type*} [Field K]

/-- The cost of a run with the accounting of the extraction by the interval product with the diagonal left out. -/
noncomputable def mainCostFixed {n t G c7 : ℕ} (run : Run K n t G c7) (L : ℝ) : ℝ :=
  P.Csq n L + prep n t + preCost D t n
    + (run.gs.map fun a => callCostFixed P D t a.natDegree L).sum
    + (run.lvsS.map fun lv => (lv.map fun a => callCostFixed P D t a.natDegree L +
        leafCost P D t n a.natDegree L).sum).sum
    + (run.lvsL.map fun lv => (lv.map fun a => nodeCostL P n t a.natDegree L).sum).sum

theorem mainCostFixed_le {n t G c7 : ℕ} (run : Run K n t G c7) {L : ℝ} (ht0 : D.t0 ≤ t) (ht : 1 ≤ t)
    (hL : 2 ≤ L) (hn : 1 ≤ n) (hRops : 0 ≤ P.Rops (sizeProg D t)) (hprep : 0 ≤ prep n t) :
    mainCostFixed (P := P) D run L ≤ 4 * mainBound U D n t c7 G L := by
  have hc0 : (0 : ℝ) ≤ numProg D t := by positivity
  have hb0 : (0 : ℝ) ≤ bitB D t := by positivity
  have hN0 : (0 : ℝ) ≤ sizeProg D t := by positivity
  set cU := callU U (numProg D t) (bitB D t) (sizeProg D t) (P.Rops (sizeProg D t)) n L with hcU
  set lU := leafU U P (bitB D t) n L with hlU
  have hcU0 : 0 ≤ cU := callU_nonneg U hn hL hc0 hb0 hN0 hRops
  have hlU0 : 0 ≤ lU := leafU_nonneg U hn hL hb0
  have hq0 : 0 ≤ U.Uq n L := U.b_q.nonneg hn hL
  have hpre0 : 0 ≤ preCost D t n := by unfold preCost; positivity
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  unfold mainCostFixed mainBound
  obtain ⟨_, hsq⟩ := U.sq n L hn hL
  have hgs_deg : (run.gs.map natDegree).sum ≤ n := by
    rw [natDegree_sum_eq (fun a ha => (run.hgmon a ha).1)]
    exact (natDegree_le_of_dvd run.hgs run.hf.ne_zero).trans run.hdeg
  have hgs : (run.gs.map fun a => callCostFixed P D t a.natDegree L).sum ≤ n * (4 * cU) := by
    have h1 := level_sum_le (lv := run.gs) (fun d => callCostFixed P D t d L) (4 * cU) (by
      intro a ha
      have hd1 := one_le_natDegree (run.hgmon a ha)
      have hdn : a.natDegree ≤ n :=
        (List.le_sum_of_mem (List.mem_map_of_mem (f := natDegree) ha)).trans hgs_deg
      have := callCostFixed_le D U ht0 hd1 hdn hL hn hRops
      linarith)
    have h2 : (((run.gs.map natDegree).sum : ℕ) : ℝ) ≤ n := by exact_mod_cast hgs_deg
    have : 0 ≤ 4 * cU := by positivity
    nlinarith
  have hsmall : (run.lvsS.map fun lv => (lv.map fun a => callCostFixed P D t a.natDegree L +
      leafCost P D t n a.natDegree L).sum).sum ≤ ((Nat.log 2 G + 2 : ℕ) : ℝ) * (n * (4 * cU + lU)) := by
    have hlev : ∀ lv ∈ run.lvsS, (lv.map fun a => callCostFixed P D t a.natDegree L +
        leafCost P D t n a.natDegree L).sum ≤ n * (4 * cU + lU) := by
      intro lv hlv
      have hsum := level_deg_sum_le run.hf run.hdeg (lv0 := run.gs) run.hgs run.chainS run.monS lv hlv
      have h1 := level_sum_le (lv := lv)
        (fun d => callCostFixed P D t d L + leafCost P D t n d L) (4 * cU + lU) (by
        intro a ha
        have hd1 := one_le_natDegree (run.monS lv hlv a ha)
        have hdn : a.natDegree ≤ n :=
          (List.le_sum_of_mem (List.mem_map_of_mem (f := natDegree) ha)).trans hsum
        have := callCostFixed_le D U ht0 hd1 hdn hL hn hRops
        have := leafCost_le U D (t := t) hd1 hdn hL hn
        nlinarith)
      have h2 : (((lv.map natDegree).sum : ℕ) : ℝ) ≤ n := by exact_mod_cast hsum
      have : 0 ≤ 4 * cU + lU := by positivity
      nlinarith
    calc _ ≤ (run.lvsS.length : ℝ) * (n * (4 * cU + lU)) := sum_le_length_mul _ _ _ hlev
      _ ≤ _ := by
        have : (run.lvsS.length : ℝ) ≤ ((Nat.log 2 G + 2 : ℕ) : ℝ) := by exact_mod_cast run.depthS
        have : 0 ≤ (n : ℝ) * (4 * cU + lU) := by positivity
        nlinarith
  have hrsmon : run.rs.prod.Monic := monic_list_prod' (fun a ha => (run.hrmon a ha).1)
  have hrs_deg : run.rs.prod.natDegree ≤ n := (natDegree_le_of_dvd run.hrs run.hf.ne_zero).trans run.hdeg
  have hlarge : (run.lvsL.map fun lv => (lv.map fun a => nodeCostL P n t a.natDegree L).sum).sum ≤
      ((c7 * (Nat.log 2 n + 1) : ℕ) : ℝ) * (n * (PolyFactor.ell n t) * (U.Uo n L / P.pc1 + U.Us n L)
        + ((n : ℝ) / t) * (n * U.Uf n L)) := by
    have hv := valid_level_of_chain hrsmon run.hbig hrs_deg (lv0 := run.rs) (dvd_refl _) run.chainL run.monL
    calc _ ≤ (run.lvsL.length : ℝ) * (n * (PolyFactor.ell n t) * (U.Uo n L / P.pc1 + U.Us n L)
        + ((n : ℝ) / t) * (n * U.Uf n L)) := by
          apply sum_le_length_mul
          intro lv hlv
          obtain ⟨hb, hs⟩ := hv lv hlv
          exact largeLevel_cost_le U ht hL hn (run.monL lv hlv) hb hs
      _ ≤ _ := by
        have h1 : (run.lvsL.length : ℝ) ≤ ((c7 * (Nat.log 2 n + 1) : ℕ) : ℝ) := by exact_mod_cast run.depthL
        have h2 : 0 ≤ (n : ℝ) * (PolyFactor.ell n t) * (U.Uo n L / P.pc1 + U.Us n L)
            + ((n : ℝ) / t) * (n * U.Uf n L) := by
          have := U.b_o.nonneg hn hL; have := U.b_s.nonneg hn hL; have := U.b_f.nonneg hn hL
          have := U.p1.1; positivity
        nlinarith
  have hlarge0 : 0 ≤ ((c7 * (Nat.log 2 n + 1) : ℕ) : ℝ) * (n * (PolyFactor.ell n t) *
      (U.Uo n L / P.pc1 + U.Us n L) + ((n : ℝ) / t) * (n * U.Uf n L)) := by
    have := U.b_o.nonneg hn hL; have := U.b_s.nonneg hn hL; have := U.b_f.nonneg hn hL
    have := U.p1.1; positivity
  have hnq : 0 ≤ (n : ℝ) * U.Uq n L := by positivity
  have hnc : 0 ≤ (n : ℝ) * cU := by positivity
  have hlg : (n : ℝ) * (4 * cU + lU) ≤ 4 * ((n : ℝ) * (cU + lU)) := by nlinarith [mul_nonneg hn0 hlU0]
  have hlg2 : ((Nat.log 2 G + 2 : ℕ) : ℝ) * (n * (4 * cU + lU)) ≤
      4 * (((Nat.log 2 G + 2 : ℕ) : ℝ) * (n * (cU + lU))) := by
    have : (0 : ℝ) ≤ ((Nat.log 2 G + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hlg this]
  have hnp : 0 ≤ ((Nat.log 2 G + 2 : ℕ) : ℝ) * (n * (cU + lU)) := by positivity
  nlinarith [hsq, hgs, hsmall, hlarge, hlg2]

end

section
variable {P : Prims} {α β : ℝ} {prep : ℕ → ℕ → ℝ}

/-- The expected cost of the algorithm with the accounting of the extraction by the interval product with the diagonal left out. -/
noncomputable def algCostFixed (P : Prims) {α β : ℝ} {prep : ℕ → ℕ → ℝ} (D : DivisorData α β prep)
    (n0 c7 : ℕ) {K : Type u} [Field K] (n : ℕ) (L : ℝ)
    (run : Run K n (tpar (max α β) n) (GC D (max α β) n) c7) : ℝ :=
  if n < n0 then P.Cfb n L else mainCostFixed (P := P) D run L

/-- **Corollary 2 with the extraction accounting of the interval product with the diagonal left out**, in the form of `U05C2.corollary2`. -/
theorem corollary2_fixed {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (P : Prims) (hC : Cited P)
    {prep : ℕ → ℕ → ℝ} (hD : DivisorHyp α β prep) (c7 : ℕ) :
    ∃ (D : DivisorData α β prep) (n0 : ℕ) (ε : ℕ → ℝ) (C0 : ℕ),
      (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ (K : Type u) [Field K] [Fintype K] [DecidableEq K] (n : ℕ), 2 ≤ n →
        ∀ run : Run K n (tpar (max α β) n) (GC D (max α β) n) c7,
          algCostFixed P D n0 c7 n (Real.logb 2 (Fintype.card K) + 2) run ≤
            (n : ℝ) ^ (1 + max α β / (1 + max α β) + ε n) * (Real.logb 2 (Fintype.card K) + 2) ^ C0 := by
  obtain ⟨D⟩ := hD
  obtain ⟨U⟩ := hC.udata
  set γ := max α β with hγdef
  have hγ : 0 ≤ γ := le_max_of_le_left hα
  obtain ⟨k, Cfb, hfb⟩ := hC.fallback
  set n0 := ⌈(D.t0 : ℝ) ^ (1 + γ)⌉₊ + 1 with hn0
  set F : ℕ → ℝ → ℝ := fun n L => 4 * mainBoundC U D γ c7 n L + ((n0 : ℝ) + 1) ^ k * L ^ Cfb with hF
  have hB : Bnd (1 + γ / (1 + γ)) F := by
    have h1 := (bnd_mainBoundC U D hγ hα hβ (le_max_left _ _) (le_max_right _ _) c7 hC.multi).const_mul 4
      (by norm_num)
    have h2 : Bnd 0 (fun (_ : ℕ) (L : ℝ) => ((n0 : ℝ) + 1) ^ k * L ^ Cfb) :=
      Bnd.mulE (bnd_const _ (by positivity)) (bnd_powL Cfb) (by simp)
    exact Bnd.addE h1 h2 le_rfl (by have : 0 ≤ γ / (1 + γ) := by positivity
                                    linarith)
  obtain ⟨C0, ε, hε0, hεt, hε⟩ := exists_eps_of_bnd hB
  refine ⟨D, n0, ε, C0, hε0, hεt, ?_⟩
  intro K _ _ _ n hn run
  set L := Real.logb 2 (Fintype.card K) + 2 with hL
  have hL2 : 2 ≤ L := by
    have : 0 ≤ Real.logb 2 (Fintype.card K) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos)
    linarith
  have hn1 : 1 ≤ n := by omega
  have hmain0 : 0 ≤ mainBoundC U D γ c7 n L := (bnd_mainBoundC U D hγ hα hβ (le_max_left _ _) (le_max_right _ _) c7
    hC.multi).nonneg hn1 hL2
  refine le_trans ?_ (hε n hn L hL2)
  unfold algCostFixed
  split_ifs with hlt
  · obtain ⟨_, hcf⟩ := hfb n L hL2
    have h1 : ((n : ℝ) + 1) ^ k ≤ ((n0 : ℝ) + 1) ^ k := by
      apply pow_le_pow_left₀ (by positivity)
      have : (n : ℝ) ≤ n0 := by exact_mod_cast hlt.le
      linarith
    have hLC : 0 ≤ L ^ Cfb := by positivity
    simp only [hF]
    nlinarith [mul_le_mul_of_nonneg_right h1 hLC]
  · have hlt' : n0 ≤ n := not_lt.1 hlt
    have hbig : (D.t0 : ℝ) ^ (1 + γ) ≤ n := by
      have : ((⌈(D.t0 : ℝ) ^ (1 + γ)⌉₊ : ℕ) : ℝ) ≤ n := by
        exact_mod_cast (by omega : ⌈(D.t0 : ℝ) ^ (1 + γ)⌉₊ ≤ n)
      exact (Nat.le_ceil _).trans this
    have ht0 : D.t0 ≤ tpar γ n := tpar_ge_of_large hγ hbig
    have ht1 : 1 ≤ tpar γ n := one_le_tpar hγ hn1
    have hsz : 1 ≤ sizeProg D (tpar γ n) := by
      unfold sizeProg
      have h1 := lenProd_pos (D.S (tpar γ n)) (fun p hp => (D.shape _ ht0 p (List.mem_append_left _ hp)).2)
      omega
    have hRops : 0 ≤ P.Rops (sizeProg D (tpar γ n)) := by
      have := hC.multi.nonneg hsz hL2
      simpa using this
    have hprep : 0 ≤ prep n (tpar γ n) := (D.compute _ n ht0 (tpar_le_n hγ hn1)).1
    have h1 := mainCostFixed_le U D run ht0 ht1 hL2 hn1 hRops hprep
    rw [mainBound_eq U D γ c7 L ht0] at h1
    have hpos : 0 ≤ ((n0 : ℝ) + 1) ^ k * L ^ Cfb := by positivity
    simp only [hF]
    linarith

end

/-- Expected bit cost, with the accounting of the extraction by the interval product with the diagonal left out, for every finite field and every input of
positive degree, including the classical range below the cutoff. -/
def DivisorTimeWired (α β : ℝ) (prep : ℕ → ℕ → ℝ) (P : Prims) (c7 : ℕ) : Prop :=
  ∃ (D : DivisorData α β prep) (n0 : ℕ) (ε : ℕ → ℝ) (C : ℕ),
    Tendsto ε atTop (𝓝 0) ∧
    ∀ (K : Type u) [Field K] [Fintype K] [DecidableEq K] (n : ℕ), 1 ≤ n →
      ∀ R : Run K n (tpar (max α β) n) (GC D (max α β) n) c7,
        let L := U05CM.fieldLog (Fintype.card K)
        let T := algCostFixed P D n0 c7 n L R
        T ≤ (n : ℝ) ^ (1 + max α β / (1 + max α β) + ε n) * L ^ C ∧
        (max α β = 1 / 3 → T ≤ (n : ℝ) ^ (5 / 4 + ε n) * L ^ C)

/-- **Corollary 2 with the extraction cost of the interval product.** The statement of `U05CM.corollary2`, with the cost of the
extraction computed from the preparatory step and the interval product of the accounting with the diagonal left out
(`callCostFixed`). The only hypotheses are the cited cost statements `Cited P` of other papers and the divisor
hypothesis. The conclusion is unchanged: `T ≤ n ^ (1 + γ/(1+γ) + ε n) L ^ C`, and `T ≤ n ^ (5/4 + ε n) L ^ C`
when `γ = 1/3`. -/
theorem corollary2_wired {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (P : Prims)
    (hc : U05CM.DivisorCosts P) {prep : ℕ → ℕ → ℝ} (hd : DivisorHyp α β prep) (c7 : ℕ) :
    DivisorTimeWired.{u} α β prep P c7 := by
  obtain ⟨D, n0, ε, C, _, hε, hb⟩ := corollary2_fixed.{u} hα hβ P hc hd c7
  obtain ⟨k, H, hfb⟩ := (show Cited P from hc).fallback
  refine ⟨D, max 2 n0, ε, C + (k + H), hε, ?_⟩
  intro K _ _ _ n hn R
  let L := U05CM.fieldLog (Fintype.card K)
  have hl : 2 ≤ L := U05CM.fieldLog_ge Fintype.card_pos
  have hl1 : 1 ≤ L := by linarith
  have h : algCostFixed P D (max 2 n0) c7 n L R ≤
      (n : ℝ) ^ (1 + max α β / (1 + max α β) + ε n) * L ^ (C + (k + H)) := by
    by_cases hn2 : 2 ≤ n
    · have he : algCostFixed P D (max 2 n0) c7 n L R = algCostFixed P D n0 c7 n L R := by
        unfold algCostFixed
        by_cases hlt : n < n0
        · rw [if_pos (by omega : n < max 2 n0), if_pos hlt]
        · rw [if_neg (by omega : ¬ n < max 2 n0), if_neg hlt]
      rw [he]
      exact (hb K n hn2 R).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hl1 (by omega)) (by positivity))
    · have hn' : n = 1 := by omega
      subst n
      unfold algCostFixed
      rw [if_pos (by omega : 1 < max 2 n0), Nat.cast_one, Real.one_rpow, one_mul]
      have hsmall := (hfb 1 L hl).2
      rw [Nat.cast_one, one_add_one_eq_two] at hsmall
      calc
        _ ≤ (2 : ℝ) ^ k * L ^ H := hsmall
        _ ≤ L ^ k * L ^ H :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hl k) (by positivity)
        _ = L ^ (k + H) := (pow_add _ _ _).symm
        _ ≤ _ := pow_le_pow_right₀ hl1 (by omega)
  refine ⟨h, ?_⟩
  intro hthird
  have he : 1 + max α β / (1 + max α β) = (5 / 4 : ℝ) := by
    rw [hthird]
    norm_num
  rw [he] at h
  exact h

end U05X
