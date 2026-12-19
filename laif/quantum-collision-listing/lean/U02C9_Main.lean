import U02C9_Iface
import U02C9_Reveal
import U02C2_Content

/-!
# Lower bound of Corollary 2 in the program query model

This module proves:
1. Regime comparison (`H_LZ_regime_inclusion` and `H_LZ_regime`): the source regime of
   `[4, Theorem 12]` imposes no restriction between domain size `N` and range size `M`, so it
   contains `U02C2.Reg N M K` (with `j = demand K`) for all `N ≥ max 100000 M₀`. Combined with
   `U02C2.ZeroQuery Adm`, `H_LZ Adm` implies the fixed-probability lower bound of `[4, Theorem 12]`
   over `N ≥ 100000` by absorbing the finite threshold `M < M₀` into the constant via the one-query
   bound.
2. Program query model adapter (`zeroQuery_progAdm` and `progAdm_of_st`): every `GProg` program of
   zero cost has an input-independent output law (by induction on `QueryModel.Prog`), and any
   `St`-valued `GProg` program lifts into `ProgAdm E` by projecting `st.out.image Prod.snd`.
3. Main lower bound (`corollary2_lower_prog` and `i_lower_prog`): `ZeroQuery (ProgAdm E) ∧ H_LZ (ProgAdm E)`
   implies `Cor2Lower (ProgAdm E)` via `U02C2.cor2_lower_of`.
4. Non-vacuity (`revealEnv_nonvac`): instantiated by the adaptive reveal environment `revealEnv`, where
   `H_LZ (ProgAdm revealEnv)` and its fixed-probability consequence with constant `1 / 12` are proved
   from an information-theoretic birthday bound over uniform functions, together with an admissible
   listing algorithm and a sublinear-query witness.
5. Failing cases: `oracleAdm` (allowing `⌊N^(2/3) / 1000⌋` queries to output `U02C2.classes f`) violates
   both `H_LZ` and its fixed-probability consequence for every `c₀ > 0` (with explicit witness at
   `N = 10^5, K = 1`), and `noZeroAdm` satisfies `H_LZ` and its fixed-probability consequence while
   violating `ZeroQuery` and `Cor2Lower`.
-/

namespace U02C9

open Finset QueryModel QueryModel.Prog CollList CollListG CollListMain U02C2

/-! ### 1. Regime comparison and derivation of the fixed-probability bound from `H_LZ` -/

/-- Case (A): the source regime of `[4, Theorem 12]` (`M₀ ≤ M` and `1 ≤ j`, with no relation between
domain size `N` and range size `M`) contains `U02C2.Reg N M K` (with `j = demand K`) for all
`N ≥ max 100000 M₀`. -/
theorem H_LZ_regime_inclusion {M₀ N M K : ℕ} (hreg : Reg N M K) (hN : M₀ ≤ N) :
    M₀ ≤ M ∧ 1 ≤ demand K := by
  have : NeZero M := ⟨Nat.pos_iff_ne_zero.1 hreg.M_pos⟩
  exact ⟨hN.trans (N_le_M hreg), demand_pos hreg.hK⟩

/-- Derivation of the fixed-probability random-function lower bound over `N ≥ 100000` from
`ZeroQuery Adm` and `H_LZ Adm`: instantiates `p₀ = 1 / 42` and absorbs the bounded range `M < M₀`
into the constant using `ZeroQuery Adm`. -/
theorem H_LZ_regime {Adm : AlgModel} (hzero : ZeroQuery Adm) (hLZ : H_LZ Adm) :
    ∃ c₀ : ℝ, LiuZhandry Adm c₀ := by
  obtain ⟨c, M₀, hc, hbound⟩ := hLZ (1 / 42) (by norm_num)
  set M₁ : ℕ := max M₀ 1
  have hM1 : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast le_max_right M₀ 1
  have hM1pos : (0 : ℝ) < (M₁ : ℝ) := lt_of_lt_of_le zero_lt_one hM1
  refine ⟨min c (1 / (4 * (M₁ : ℝ))), lt_min hc (by positivity), ?_⟩
  intro N M _ j T law hN hj hNM hjM hA hs
  have hX : 0 ≤ (j : ℝ) ^ ((2 : ℝ) / 3) * (M : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  by_cases hM : M₀ ≤ M
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hX).trans (hbound N M j T law hM hj hA hs)
  · push Not at hM
    have hT1 : 1 ≤ T := by
      by_contra hT
      have hT0 : T = 0 := by omega
      subst hT0
      have hcst := hzero N M law hA
      have heq : law = fun _ => law (fun _ => ⟨0, NeZero.pos M⟩) := funext fun g => hcst _ _
      rw [heq] at hs
      have hle := succProb_const_le (N := N) (M := M) hj (law (fun _ => ⟨0, NeZero.pos M⟩))
      have hNr : (100000 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hN.trans hNM
      have hinv : 1 / (M : ℝ) ≤ 1 / 100000 := one_div_le_one_div_of_le (by norm_num) hNr
      linarith
    have hMM1 : M ≤ M₁ := hM.le.trans (le_max_left M₀ 1)
    have hjM' : j * M ≤ (4 * M) * M := by
      have hsq : N ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hNM 2
      have h4 : 4 * N ^ 2 ≤ (4 * M) * M := by
        calc 4 * N ^ 2 ≤ 4 * M ^ 2 := Nat.mul_le_mul_left 4 hsq
          _ = (4 * M) * M := by ring
      exact hjM.trans h4
    have hj4M : j ≤ 4 * M := Nat.le_of_mul_le_mul_right hjM' (NeZero.pos M)
    have hj4M1 : j ≤ 4 * M₁ := by omega
    have hjr : (j : ℝ) ≤ 4 * (M₁ : ℝ) := by exact_mod_cast hj4M1
    have hMr : (M : ℝ) ≤ 4 * (M₁ : ℝ) := by
      have : (M : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hMM1
      linarith
    have h1 : (j : ℝ) ^ ((2 : ℝ) / 3) ≤ (4 * (M₁ : ℝ)) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hjr (by norm_num)
    have h2 : (M : ℝ) ^ ((1 : ℝ) / 3) ≤ (4 * (M₁ : ℝ)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hMr (by norm_num)
    have hprod : (j : ℝ) ^ ((2 : ℝ) / 3) * (M : ℝ) ^ ((1 : ℝ) / 3) ≤ 4 * (M₁ : ℝ) := by
      calc (j : ℝ) ^ ((2 : ℝ) / 3) * (M : ℝ) ^ ((1 : ℝ) / 3)
          ≤ (4 * (M₁ : ℝ)) ^ ((2 : ℝ) / 3) * (4 * (M₁ : ℝ)) ^ ((1 : ℝ) / 3) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (4 * (M₁ : ℝ)) ^ ((2 : ℝ) / 3 + (1 : ℝ) / 3) :=
            (Real.rpow_add (by positivity) _ _).symm
        _ = 4 * (M₁ : ℝ) := by
            rw [show ((2 : ℝ) / 3 + (1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one]
    have hT1r : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
    calc min c (1 / (4 * (M₁ : ℝ))) * ((j : ℝ) ^ ((2 : ℝ) / 3) * (M : ℝ) ^ ((1 : ℝ) / 3))
        ≤ (1 / (4 * (M₁ : ℝ))) * ((j : ℝ) ^ ((2 : ℝ) / 3) * (M : ℝ) ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hX
      _ ≤ (1 / (4 * (M₁ : ℝ))) * (4 * (M₁ : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 1 := one_div_mul_cancel (by positivity : (0 : ℝ) < 4 * (M₁ : ℝ)).ne'
      _ ≤ (T : ℝ) := hT1r

/-! ### 2. Program query model adapter and `ZeroQuery` -/

/-- A `GProg` program with zero `E.cost` produces an input-independent output law (induction on `Prog`). -/
theorem lawOut_indep_of_costLE_zero (E : ProgEnv) {N M : ℕ} {γ : Type}
    (p : GProg (Fin N) (Fin M) γ) (hp : CostLE (E.cost N M) p 0) (f g : Fin N → Fin M) :
    lawOut (E.ans N M f) p = lawOut (E.ans N M g) p := by
  induction p with
  | pure a => rfl
  | query q k ih =>
    have ⟨hq, hk⟩ : E.cost N M q ≤ 0 ∧ ∀ r, CostLE (E.cost N M) (k r) (0 - E.cost N M q) := by
      cases hp with
      | query _ _ _ hq hk => exact ⟨hq, hk⟩
    have hq0 : E.cost N M q = 0 := Nat.eq_zero_of_le_zero hq
    have hans : E.ans N M f q = E.ans N M g q := E.zero_indep N M q hq0 f g
    simp only [lawOut, hans]
    congr 1
    funext r
    exact ih r (by simpa using hk r)

/-- Every program environment induces a query model satisfying `U02C2.ZeroQuery`. -/
theorem zeroQuery_progAdm (E : ProgEnv) : ZeroQuery (ProgAdm E) := by
  intro N M law hA f g
  obtain ⟨p, hp, hlaw⟩ := hA
  rw [hlaw f, hlaw g]
  exact lawOut_indep_of_costLE_zero E p hp f g

/-- Adapter for `St`-valued programs (the output type of `CollListG.listProg`): projecting
`st.out.image Prod.snd` preserves the query budget `T` and yields an admissible law in `ProgAdm E`. -/
theorem progAdm_of_st (E : ProgEnv) {N M T : ℕ}
    (p : GProg (Fin N) (Fin M) (St (Fin N) (Fin M))) (hp : CostLE (E.cost N M) p T) :
    ProgAdm E N M T (fun f => (lawOut (E.ans N M f) p).map fun st => st.out.image Prod.snd) := by
  refine ⟨p.bind fun st => Prog.pure (st.out.image Prod.snd), ?_, ?_⟩
  · rw [← Nat.add_zero T]
    exact costLE_bind (E.cost N M) hp fun st => CostLE.pure (st.out.image Prod.snd) 0
  · intro f
    rw [lawOut_bind]
    rfl

/-! ### 3. Corollary 2 lower bound for `ProgAdm E` (`I_Lower`) -/

/-- Corollary 2 lower bound in the program query model `ProgAdm E`, derived from `H_LZ` via
`H_LZ_regime` and `U02C2.cor2_lower_of`. -/
theorem corollary2_lower_prog (E : ProgEnv)
    (h : ZeroQuery (ProgAdm E) ∧ H_LZ (ProgAdm E)) : Cor2Lower (ProgAdm E) := by
  obtain ⟨c₀, hLZ⟩ := H_LZ_regime h.1 h.2
  exact cor2_lower_of h.1 hLZ

/-- The lower-bound interface `I_Lower E` follows directly from `H_LZ (ProgAdm E)`. -/
theorem i_lower_prog (E : ProgEnv) (hLZ : H_LZ (ProgAdm E)) : I_Lower E :=
  ⟨zeroQuery_progAdm E, corollary2_lower_prog E ⟨zeroQuery_progAdm E, hLZ⟩⟩

/-- Existential interface witness derived from `i_lower_prog`. -/
theorem i_lower_ex_of (E : ProgEnv) (hLZ : H_LZ (ProgAdm E)) : I_Lower_ex :=
  ⟨ProgAdm E, i_lower_prog E hLZ⟩

/-! ### 4. Non-vacuity via the adaptive reveal environment -/

/-- Corollary 2 lower bound holds unconditionally in `ProgAdm revealEnv`. -/
theorem cor2_lower_revealEnv : Cor2Lower (ProgAdm revealEnv) :=
  corollary2_lower_prog revealEnv ⟨zeroQuery_progAdm revealEnv, H_LZ_revealEnv⟩

/-- Joint non-vacuity of the lower-bound hypotheses and conclusion in the adaptive reveal environment:
`ProgAdm revealEnv` satisfies `ZeroQuery`, `H_LZ`, the fixed-probability lower bound (with constant
`1 / 12`), and `Cor2Lower`; admits a correct listing algorithm at `N = 4, K = 1, M = 16, T = 4`; and
admits a `2`-query program at `N = 100` outside `U02C2.fullModel`. -/
theorem revealEnv_nonvac :
    ZeroQuery (ProgAdm revealEnv) ∧
    H_LZ (ProgAdm revealEnv) ∧
    LiuZhandry (ProgAdm revealEnv) (1 / 12) ∧
    Cor2Lower (ProgAdm revealEnv) ∧
    (∃ (N M K T : ℕ) (_ : NeZero M) (law : (Fin N → Fin M) → PMF (Out N)),
      2 ≤ N ∧ 1 ≤ K ∧ (K : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 5) ∧ M = ⌈(N : ℝ) ^ 2 / K⌉₊ ∧
      ProgAdm revealEnv N M T law ∧
      ∀ f, Promised K f → (2 : ℝ) / 3 ≤ (law f (U02C2.classes f)).toReal) ∧
    (∃ law : (Fin 100 → Fin 100) → PMF (Out 100),
      ProgAdm revealEnv 100 100 2 law ∧ ¬ U02C2.fullModel 100 100 2 law) := by
  refine ⟨zeroQuery_progAdm revealEnv, H_LZ_revealEnv, LZ_revealEnv, cor2_lower_revealEnv, ?_,
    revealEnv_sublinear_witness⟩
  refine ⟨4, 16, 1, 4, ⟨by norm_num⟩, fun f => PMF.pure (U02C2.classes f), by norm_num, le_rfl, ?_,
    ?_, (revealEnv_scan_alg 4 16).1, fun f _ => (revealEnv_scan_alg 4 16).2 f⟩
  · simpa using Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) ≤ 2 / 5)
  · norm_num

/-! ### 5. Failing cases -/

/-- An oracle query model allowing `⌊N^(2/3) / 1000⌋` queries to output `U02C2.classes f` exactly. -/
def oracleAdm : AlgModel := fun N _ T law =>
  T = ⌊(N : ℝ) ^ ((2 : ℝ) / 3) / 1000⌋₊ ∧ law = fun f => PMF.pure (U02C2.classes f)

theorem floor_10e5_rpow : ⌊(100000 : ℝ) ^ ((2 : ℝ) / 3) / 1000⌋₊ = 2 := by
  rw [Nat.floor_eq_iff (by positivity)]
  have h100000 : (0 : ℝ) ≤ 100000 := by norm_num
  have hcube : ((100000 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = (100000 : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h100000,
      show ((2 : ℝ) / 3 * ((3 : ℕ) : ℝ)) = 2 by norm_num, Real.rpow_two]
  have hlo : (2000 : ℝ) ≤ (100000 : ℝ) ^ ((2 : ℝ) / 3) := by
    apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity)
    rw [hcube]
    norm_num
  have hhi : (100000 : ℝ) ^ ((2 : ℝ) / 3) < 3000 := by
    by_contra h
    push Not at h
    have h3 : (3000 : ℝ) ^ 3 ≤ ((100000 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) h 3
    rw [hcube] at h3
    norm_num at h3
  push_cast
  constructor <;> linarith

/-- Explicit witness at `N = 10^5, K = 1, M = 10^10`: `oracleAdm` succeeds with probability at least
`1 / 42` in `T = 2` queries, whereas `(1 / 1000) * j^(2/3) * M^(1/3) > 2`. -/
theorem oracleAdm_at_10e5 :
    Reg 100000 (100000 ^ 2) 1 ∧
    oracleAdm 100000 (100000 ^ 2) 2 (fun f => PMF.pure (U02C2.classes f)) ∧
    (1 : ℝ) / 42 ≤ succProb (demand 1) (fun f : Fin 100000 → Fin (100000 ^ 2) =>
      PMF.pure (U02C2.classes f)) ∧
    ¬ ((1 / 1000 : ℝ) * (((demand 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) *
      (((100000 ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3))) ≤ ((2 : ℕ) : ℝ)) := by
  have : NeZero (100000 ^ 2) := ⟨by norm_num⟩
  have hreg : Reg 100000 (100000 ^ 2) 1 := reg_content
  refine ⟨hreg, ⟨by simpa using floor_10e5_rpow.symm, rfl⟩, ?_, ?_⟩
  · exact succProb_ge hreg _ fun f _ => by simp [PMF.pure_apply]; norm_num
  · intro hle
    have hd1 : demand 1 = 1 := by simp [demand]
    rw [hd1] at hle
    have hM : (((100000 ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) = (100000 : ℝ) ^ ((2 : ℝ) / 3) := by
      have hcast : ((100000 ^ 2 : ℕ) : ℝ) = (100000 : ℝ) ^ (2 : ℝ) := by
        rw [Real.rpow_two]; norm_num
      rw [hcast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 100000)]
      norm_num
    rw [Nat.cast_one, Real.one_rpow, one_mul, hM] at hle
    have hgt : (2000 : ℝ) < (100000 : ℝ) ^ ((2 : ℝ) / 3) := by
      by_contra h
      push Not at h
      have h3 : ((100000 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 ≤ (2000 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h 3
      rw [← Real.rpow_natCast ((100000 : ℝ) ^ ((2 : ℝ) / 3)),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 100000),
        show ((2 : ℝ) / 3 * ((3 : ℕ) : ℝ)) = 2 by norm_num, Real.rpow_two] at h3
      norm_num at h3
    push_cast at hle
    linarith

/-- Helper constructing a valid `Reg N M K` instance for any `K ≥ 1` and `N ≥ max 100000 (K ^ 3)`. -/
theorem reg_of_K_cube {K N : ℕ} (hK : 1 ≤ K) (hN1 : 100000 ≤ N) (hN2 : K ^ 3 ≤ N) :
    Reg N ⌈(N : ℝ) ^ 2 / (K : ℝ)⌉₊ K ∧ 0 < ⌈(N : ℝ) ^ 2 / (K : ℝ)⌉₊ := by
  set M : ℕ := ⌈(N : ℝ) ^ 2 / (K : ℝ)⌉₊
  have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hK5 : K ^ 5 ≤ N ^ 2 := by
    have h1 : K ^ 5 ≤ K ^ 6 := Nat.pow_le_pow_right hK (by norm_num)
    have h2 : K ^ 6 = (K ^ 3) ^ 2 := by ring
    exact h1.trans (h2 ▸ Nat.pow_le_pow_left hN2 2)
  have hM1 : N ^ 2 ≤ M * K := by
    have : (N : ℝ) ^ 2 / (K : ℝ) ≤ (M : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hKr] at this
    exact_mod_cast this
  have hM2 : M * K < N ^ 2 + K := by
    have : (M : ℝ) < (N : ℝ) ^ 2 / (K : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (M : ℝ) * (K : ℝ) < (N : ℝ) ^ 2 + (K : ℝ) := by
      calc (M : ℝ) * (K : ℝ) < ((N : ℝ) ^ 2 / (K : ℝ) + 1) * (K : ℝ) := by gcongr
        _ = (N : ℝ) ^ 2 + (K : ℝ) := by field_simp
    exact_mod_cast h2
  have hreg : Reg N M K := ⟨hN1, hK, hK5, hM1, hM2⟩
  exact ⟨hreg, hreg.M_pos⟩

/-- The fixed-probability lower bound fails for `oracleAdm` for every `c₀ : ℝ`. -/
theorem oracleAdm_not_LZ (c₀ : ℝ) : ¬ LiuZhandry oracleAdm c₀ := by
  intro hLZ
  have hc₀ : 0 < c₀ := hLZ.1
  let K : ℕ := ⌈(16 / c₀) ^ 3⌉₊ + 1
  let N : ℕ := max 100000 (K ^ 3)
  let M : ℕ := ⌈(N : ℝ) ^ 2 / (K : ℝ)⌉₊
  have hK : 1 ≤ K := by omega
  have ⟨hreg, hMpos⟩ := reg_of_K_cube hK (le_max_left _ _) (le_max_right _ _)
  have : NeZero M := ⟨Nat.pos_iff_ne_zero.1 hMpos⟩
  let T : ℕ := ⌊(N : ℝ) ^ ((2 : ℝ) / 3) / 1000⌋₊
  have hA : oracleAdm N M T (fun f => PMF.pure (U02C2.classes f)) := ⟨rfl, rfl⟩
  have hcorr : ∀ f : Fin N → Fin M, Promised K f →
      (2 : ℝ) / 3 ≤ ((PMF.pure (U02C2.classes f) : PMF (Out N)) (U02C2.classes f)).toReal := fun f _ => by
    simp [PMF.pure_apply]; norm_num
  have hlo := lower_large hLZ hreg _ hA hcorr
  have hTle : (T : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) / 1000 := Nat.floor_le (by positivity)
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 100000 ≤ N := hreg.hN
    exact_mod_cast (by omega : 0 < N)
  have hN23 : (0 : ℝ) < (N : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  have hKgt : (16 / c₀) ^ 3 < (K : ℝ) := by
    have hceil : (16 / c₀) ^ 3 ≤ (⌈(16 / c₀) ^ 3⌉₊ : ℝ) := Nat.le_ceil _
    have : (K : ℝ) = (⌈(16 / c₀) ^ 3⌉₊ : ℝ) + 1 := by
      change ((⌈(16 / c₀) ^ 3⌉₊ + 1 : ℕ) : ℝ) = _
      push_cast; rfl
    linarith
  have hK13 : 16 / c₀ < (K : ℝ) ^ ((1 : ℝ) / 3) := by
    have hpow : ((16 / c₀) ^ 3) ^ ((1 : ℝ) / 3) < (K : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow (by positivity) hKgt (by norm_num)
    have heq : ((16 / c₀) ^ 3) ^ ((1 : ℝ) / 3) = 16 / c₀ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one]
    rwa [heq] at hpow
  have hmul : 1 * (N : ℝ) ^ ((2 : ℝ) / 3) <
      c₀ / 16 * ((N : ℝ) ^ ((2 : ℝ) / 3) * (K : ℝ) ^ ((1 : ℝ) / 3)) := by
    have h1 : 1 < c₀ / 16 * (K : ℝ) ^ ((1 : ℝ) / 3) := by
      have := mul_lt_mul_of_pos_left hK13 (by positivity : 0 < c₀ / 16)
      have heq : c₀ / 16 * (16 / c₀) = 1 := by field_simp
      linarith
    have h2 := mul_lt_mul_of_pos_right h1 hN23
    have hcomm : c₀ / 16 * (K : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((2 : ℝ) / 3) =
        c₀ / 16 * ((N : ℝ) ^ ((2 : ℝ) / 3) * (K : ℝ) ^ ((1 : ℝ) / 3)) := by ring
    linarith
  linarith

/-- `H_LZ oracleAdm` fails. -/
theorem oracleAdm_not_H_LZ : ¬ H_LZ oracleAdm := by
  intro hLZ
  obtain ⟨c, M₀, hc, hbound⟩ := hLZ (1 / 42) (by norm_num)
  let K : ℕ := ⌈(16 / c) ^ 3⌉₊ + 1
  let N : ℕ := max (max 100000 M₀) (K ^ 3)
  let M : ℕ := ⌈(N : ℝ) ^ 2 / (K : ℝ)⌉₊
  have hK : 1 ≤ K := by omega
  have hN100 : 100000 ≤ N := (le_max_left 100000 M₀).trans (le_max_left _ _)
  have hNM0 : M₀ ≤ N := (le_max_right 100000 M₀).trans (le_max_left _ _)
  have ⟨hreg, hMpos⟩ : Reg N M K ∧ 0 < M := reg_of_K_cube hK hN100 (le_max_right _ _)
  have : NeZero M := ⟨Nat.pos_iff_ne_zero.1 hMpos⟩
  obtain ⟨hMM0, hdem⟩ := H_LZ_regime_inclusion hreg hNM0
  let T : ℕ := ⌊(N : ℝ) ^ ((2 : ℝ) / 3) / 1000⌋₊
  have hA : oracleAdm N M T (fun f => PMF.pure (U02C2.classes f)) := ⟨rfl, rfl⟩
  have hs : (1 : ℝ) / 42 ≤ succProb (demand K) (fun f : Fin N → Fin M => PMF.pure (U02C2.classes f)) :=
    succProb_ge hreg _ fun f _ => by simp [PMF.pure_apply]; norm_num
  have hlo1 := hbound N M (demand K) T _ hMM0 hdem hA hs
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hMposr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hMpos
  have hsize : (N : ℝ) ^ 2 ≤ (M : ℝ) * (K : ℝ) := by
    have hM1 : ((N ^ 2 : ℕ) : ℝ) ≤ ((M * K : ℕ) : ℝ) := Nat.cast_le.2 hreg.hM1
    rw [Nat.cast_pow, Nat.cast_mul] at hM1
    exact hM1
  have hsc := lower_scale hNpos hMposr hK hsize
  have hlo : c / 16 * ((N : ℝ) ^ ((2 : ℝ) / 3) * (K : ℝ) ^ ((1 : ℝ) / 3)) ≤ (T : ℝ) := by
    have := mul_le_mul_of_nonneg_left hsc hc.le
    linarith
  have hTle : (T : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) / 1000 := Nat.floor_le (by positivity)
  have hN23 : (0 : ℝ) < (N : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  have hKgt : (16 / c) ^ 3 < (K : ℝ) := by
    have hceil : (16 / c) ^ 3 ≤ (⌈(16 / c) ^ 3⌉₊ : ℝ) := Nat.le_ceil _
    have : (K : ℝ) = (⌈(16 / c) ^ 3⌉₊ : ℝ) + 1 := by
      change ((⌈(16 / c) ^ 3⌉₊ + 1 : ℕ) : ℝ) = _
      push_cast; rfl
    linarith
  have hK13 : 16 / c < (K : ℝ) ^ ((1 : ℝ) / 3) := by
    have hpow : ((16 / c) ^ 3) ^ ((1 : ℝ) / 3) < (K : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow (by positivity) hKgt (by norm_num)
    have heq : ((16 / c) ^ 3) ^ ((1 : ℝ) / 3) = 16 / c := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one]
    rwa [heq] at hpow
  have h1 : 1 < c / 16 * (K : ℝ) ^ ((1 : ℝ) / 3) := by
    have := mul_lt_mul_of_pos_left hK13 (by positivity : 0 < c / 16)
    have heq : c / 16 * (16 / c) = 1 := by field_simp
    linarith
  have h2 := mul_lt_mul_of_pos_right h1 hN23
  have hcomm : c / 16 * (K : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((2 : ℝ) / 3) =
      c / 16 * ((N : ℝ) ^ ((2 : ℝ) / 3) * (K : ℝ) ^ ((1 : ℝ) / 3)) := by ring
  linarith

/-- A query model matching `ProgAdm revealEnv` everywhere except that at `N = 2, M = 4` it allows
`0` queries to output `U02C2.classes f` directly, dropping `ZeroQuery`. -/
def noZeroAdm : AlgModel := fun N M T law =>
  ProgAdm revealEnv N M T law ∨
    (N = 2 ∧ M = 4 ∧ T = 0 ∧ law = fun f => PMF.pure (U02C2.classes f))

/-- `H_LZ noZeroAdm` holds (shifting the threshold `M₀` above `4`). -/
theorem noZeroAdm_H_LZ : H_LZ noZeroAdm := by
  intro p₀ hp₀
  obtain ⟨c, M₀, hc, hbound⟩ := H_LZ_revealEnv p₀ hp₀
  refine ⟨c, max M₀ 5, hc, ?_⟩
  intro N M _ j T law hM hj hA hs
  rcases hA with hrev | ⟨_, hM4, _, _⟩
  · exact hbound N M j T law ((le_max_left M₀ 5).trans hM) hj hrev hs
  · have : 5 ≤ M := (le_max_right M₀ 5).trans hM
    omega

/-- The fixed-probability lower bound holds for `noZeroAdm` with constant `1 / 12` (`N = 2` is below
`100000`). -/
theorem noZeroAdm_LZ : LiuZhandry noZeroAdm (1 / 12) := by
  refine ⟨by norm_num, ?_⟩
  intro N M _ j T law hN hj hNM hjM hA hs
  rcases hA with hrev | ⟨hN2, _, _, _⟩
  · exact LZ_revealEnv.2 N M j T law hN hj hNM hjM hrev hs
  · omega

/-- `noZeroAdm` violates `ZeroQuery`: at `N = 2, M = 4, T = 0`, the constant function and an
injective function yield distinct outputs. -/
theorem noZeroAdm_not_zero : ¬ ZeroQuery noZeroAdm := by
  intro hzero
  have hA : noZeroAdm 2 4 0 (fun f => PMF.pure (U02C2.classes f)) := Or.inr ⟨rfl, rfl, rfl, rfl⟩
  let fconst : Fin 2 → Fin 4 := fun _ => ⟨0, by decide⟩
  let finj : Fin 2 → Fin 4 := fun x => ⟨x.val, by omega⟩
  have heq := hzero 2 4 _ hA fconst finj
  have hval : (PMF.pure (U02C2.classes fconst) : PMF (Out 2)) (U02C2.classes fconst) =
      (PMF.pure (U02C2.classes finj) : PMF (Out 2)) (U02C2.classes fconst) :=
    congrArg (fun p => p (U02C2.classes fconst)) heq
  have hne : U02C2.classes fconst ≠ U02C2.classes finj := by
    intro hcl
    have hmem : (Finset.univ : Finset (Fin 2)) ∈ U02C2.classes fconst := by
      unfold U02C2.classes
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_image.2 ⟨⟨0, by decide⟩, Finset.mem_image.2 ⟨⟨0, by decide⟩,
        Finset.mem_univ _, rfl⟩, ?_⟩, by simp⟩
      ext x; simp [fconst]
    rw [hcl] at hmem
    simp only [U02C2.classes, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hmem
    obtain ⟨⟨v, _, hv⟩, _⟩ := hmem
    have hf0 : finj ⟨0, by decide⟩ = v :=
      (Finset.mem_filter.1 ((Finset.ext_iff.1 hv ⟨0, by decide⟩).2 (Finset.mem_univ _))).2
    have hf1 : finj ⟨1, by decide⟩ = v :=
      (Finset.mem_filter.1 ((Finset.ext_iff.1 hv ⟨1, by decide⟩).2 (Finset.mem_univ _))).2
    have : (finj ⟨0, by decide⟩).val = (finj ⟨1, by decide⟩).val := congrArg Fin.val (hf0.trans hf1.symm)
    simp [finj] at this
  simp [PMF.pure_apply, hne] at hval

/-- Without `ZeroQuery`, `Cor2Lower` fails even when `H_LZ` and its fixed-probability consequence
both hold. -/
theorem noZeroAdm_not_cor2 : ¬ Cor2Lower noZeroAdm := by
  rintro ⟨c₁, hc₁, h⟩
  have : NeZero (4 : ℕ) := ⟨by norm_num⟩
  have hA : noZeroAdm 2 4 0 (fun f => PMF.pure (U02C2.classes f)) := Or.inr ⟨rfl, rfl, rfl, rfl⟩
  have hbound := h 2 4 1 0 (fun f => PMF.pure (U02C2.classes f)) (by norm_num) le_rfl
    (by simpa using Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 2 / 5))
    (by norm_num) hA (fun f _ => by simp [PMF.pure_apply]; norm_num)
  have hpos : (0 : ℝ) < c₁ * ((2 : ℝ) ^ ((2 : ℝ) / 3) * (1 : ℝ) ^ ((1 : ℝ) / 3)) := by positivity
  simp only [Nat.cast_zero, Nat.cast_ofNat, Nat.cast_one] at hbound
  linarith

/-- Summary of the `ZeroQuery` failing case. -/
theorem noZeroAdm_fails_zero_and_cor2 :
    H_LZ noZeroAdm ∧ LiuZhandry noZeroAdm (1 / 12) ∧ ¬ ZeroQuery noZeroAdm ∧ ¬ Cor2Lower noZeroAdm :=
  ⟨noZeroAdm_H_LZ, noZeroAdm_LZ, noZeroAdm_not_zero, noZeroAdm_not_cor2⟩

end U02C9
