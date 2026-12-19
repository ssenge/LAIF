import U02C9_Main

/-!
# Quantum-model formulation of the Corollary 2 lower bound

This module separates the published quantum query lower bound `[4, Theorem 12]` from the simulation
property of a program execution environment `E : U02C9.ProgEnv`:
1. `H_LZ_Q QAdm`: `[4, Theorem 12]` stated over an abstract quantum query model `QAdm : AlgModel`
   at the fixed constant success probability `1 / 42` in the regime `1 ≤ j ≤ sqrt M`, matching the
   `j = o(M)` loss of `[4, Lemma 7]`.
2. `QSim QAdm E`: the simulation hypothesis stating that every `T`-budget program in `ProgAdm E`
   induces an output law in `QAdm` at query budget `T`.
3. Regime inequalities from `U02C2.Reg N M K`: `demand K ≤ N^(2/5)`, `N^(8/5) ≤ M`,
   `demand K ≤ M^(1/4)`, `demand K ≤ sqrt M`, and `j ≤ sqrt M` for every `j` with `j * M ≤ 4 N^2`.
4. `lower_prog_of_Q`: derives `Cor2Lower (ProgAdm E)` from `H_LZ_Q QAdm`, `QSim QAdm E`, and
   `ZeroQuery (ProgAdm E)` via `U02C2.cor2_lower_of`, absorbing `M < M₀` via `ZeroQuery`.
5. Non-vacuity (`QAdm_reveal`, `lower_prog_of_Q_nonvac`) via `U02C9.revealEnv`, and failing case
   (`cheatEnv`, `cheatEnv_not_QSim`): an environment with a cost-1 collision-list query violates
   `QSim QAdm cheatEnv` for every `QAdm` satisfying `H_LZ_Q QAdm`.
-/

namespace U02C9Q

open Finset QueryModel QueryModel.Prog CollList CollListG CollListMain U02C2 U02C9

/-! ### 1. Quantum query lower bound hypothesis and simulation property -/

/-- Named hypothesis for `[4, Theorem 12]` over an abstract quantum query model `QAdm : AlgModel`.

Source statement (`[4, Theorem 12]`):
"Theorem 12. For any quantum algorithm, given a random function f : X -> Y where |Y| = N, it needs
to make Omega(j^{2/3} N^{1/3}) quantum queries to find j 2-collisions with constant probability."

Parameters and regime:
* `QAdm : AlgModel` is a predicate where `QAdm N M T law` asserts that `law` is the output law,
  on oracle `f : Fin N → Fin M` (evaluated over a uniformly random `f` in `succProb`), of a
  quantum algorithm making at most `T` oracle queries to `f`.
* Domain and range: `X = Fin N` of finite size `N` and `Y = Fin M` of size `M` (`[NeZero M]`,
  denoted `N` in `[4]`).
* Regime restriction `1 ≤ j` and `(j : ℝ) ≤ Real.sqrt M`: the proof of `[4, Theorem 12]` uses
  `[4, Lemma 7]` with additive loss `sqrt(2 j / M)`, so the bound is proved for `j = o(M)` (and
  for constant `j` in `[4, Corollary 11]`). The condition `j ≤ sqrt M` lies inside `j = o(M)`.
* Constant probability: `p₀ = 1 / 42` is a fixed positive constant of the form "constant
  probability". Pairwise disjoint 2-collisions counted by `U02C2.succProb j law` are in particular
  `j` distinct 2-collisions. -/
def H_LZ_Q (QAdm : AlgModel) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ M₀ : ℕ,
    ∀ (N M : ℕ) [NeZero M] (j T : ℕ) (law : (Fin N → Fin M) → PMF (Out N)),
      M₀ ≤ M → 1 ≤ j → (j : ℝ) ≤ Real.sqrt (M : ℝ) → QAdm N M T law →
      (1 : ℝ) / 42 ≤ succProb j law →
      c * ((j : ℝ) ^ ((2 : ℝ) / 3) * (M : ℝ) ^ ((1 : ℝ) / 3)) ≤ (T : ℝ)

/-- Simulation property of the program cost model relative to `QAdm`: every query of `E` is
realised by a quantum circuit with at most its charged number of oracle calls; adaptive classical
control and post-processing are free. -/
def QSim (QAdm : AlgModel) (E : ProgEnv) : Prop :=
  ∀ (N M T : ℕ) (law : (Fin N → Fin M) → PMF (Out N)),
    ProgAdm E N M T law → QAdm N M T law

/-! ### 2. Regime inequalities from `U02C2.Reg` -/

/-- For every `K ≥ 1`, the collision demand satisfies `demand K ≤ K`. -/
theorem demand_le_K {K : ℕ} (hK : 1 ≤ K) : demand K ≤ K := by
  unfold demand
  split_ifs with h64
  · exact Nat.ceil_le.2 (by
      have hKr : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      linarith)
  · exact hK

/-- In the regime `Reg N M K`, the range size satisfies `K^4 ≤ M`. -/
theorem reg_K_pow_four_le_M {N M K : ℕ} (h : Reg N M K) : K ^ 4 ≤ M := by
  have h1 : K ^ 4 * K ≤ M * K := by
    calc K ^ 4 * K = K ^ 5 := by ring
      _ ≤ N ^ 2 := h.hK5
      _ ≤ M * K := h.hM1
  exact Nat.le_of_mul_le_mul_right h1 (by have := h.hK; omega)

/-- In the regime `Reg N M K`, the demand satisfies `demand K ≤ N^(2/5)`. -/
theorem reg_demand_le_N_rpow {N M K : ℕ} (h : Reg N M K) :
    ((demand K : ℕ) : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 5) := by
  have h5 : (demand K) ^ 5 ≤ N ^ 2 :=
    (Nat.pow_le_pow_left (demand_le_K h.hK) 5).trans h.hK5
  have h5r : ((demand K : ℕ) : ℝ) ^ (5 : ℕ) ≤ (N : ℝ) ^ (2 : ℕ) := by exact_mod_cast h5
  have hrpow : (((demand K : ℕ) : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) ≤
      ((N : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 5) :=
    Real.rpow_le_rpow (by positivity) h5r (by norm_num)
  have hlhs : (((demand K : ℕ) : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) = ((demand K : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      show ((5 : ℕ) : ℝ) * ((1 : ℝ) / 5) = 1 by norm_num, Real.rpow_one]
  have hrhs : ((N : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 5) = (N : ℝ) ^ ((2 : ℝ) / 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 5) = (2 : ℝ) / 5 by norm_num]
  linarith

/-- In the regime `Reg N M K`, the range size satisfies `N^(8/5) ≤ M`. -/
theorem reg_N_rpow_le_M {N M K : ℕ} (h : Reg N M K) :
    (N : ℝ) ^ ((8 : ℝ) / 5) ≤ (M : ℝ) := by
  have hN8 : N ^ 8 ≤ M ^ 5 := by
    have hmul : N ^ 8 * N ^ 2 ≤ M ^ 5 * N ^ 2 := by
      calc N ^ 8 * N ^ 2 = (N ^ 2) ^ 5 := by ring
        _ ≤ (M * K) ^ 5 := Nat.pow_le_pow_left h.hM1 5
        _ = M ^ 5 * K ^ 5 := by ring
        _ ≤ M ^ 5 * N ^ 2 := Nat.mul_le_mul_left _ h.hK5
    have hN2pos : 0 < N ^ 2 := Nat.pow_pos (by have := h.hN; omega)
    exact Nat.le_of_mul_le_mul_right hmul hN2pos
  have hN8r : (N : ℝ) ^ (8 : ℕ) ≤ (M : ℝ) ^ (5 : ℕ) := by exact_mod_cast hN8
  have hrpow : ((N : ℝ) ^ (8 : ℕ)) ^ ((1 : ℝ) / 5) ≤ ((M : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) :=
    Real.rpow_le_rpow (by positivity) hN8r (by norm_num)
  have hlhs : ((N : ℝ) ^ (8 : ℕ)) ^ ((1 : ℝ) / 5) = (N : ℝ) ^ ((8 : ℝ) / 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      show ((8 : ℕ) : ℝ) * ((1 : ℝ) / 5) = (8 : ℝ) / 5 by norm_num]
  have hrhs : ((M : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) = (M : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      show ((5 : ℕ) : ℝ) * ((1 : ℝ) / 5) = 1 by norm_num, Real.rpow_one]
  linarith

/-- In the regime `Reg N M K`, the demand satisfies `demand K ≤ M^(1/4)`. -/
theorem reg_demand_le_M_quarter {N M K : ℕ} (h : Reg N M K) :
    ((demand K : ℕ) : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 4) := by
  have h4 : (demand K) ^ 4 ≤ M :=
    (Nat.pow_le_pow_left (demand_le_K h.hK) 4).trans (reg_K_pow_four_le_M h)
  have h4r : ((demand K : ℕ) : ℝ) ^ (4 : ℕ) ≤ (M : ℝ) := by exact_mod_cast h4
  have hrpow : (((demand K : ℕ) : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) ≤ (M : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow (by positivity) h4r (by norm_num)
  have hlhs : (((demand K : ℕ) : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = ((demand K : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      show ((4 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one]
  linarith

/-- In the regime `Reg N M K`, the demand satisfies `demand K ≤ sqrt M`. -/
theorem reg_demand_le_sqrt_M {N M K : ℕ} (h : Reg N M K) :
    ((demand K : ℕ) : ℝ) ≤ Real.sqrt (M : ℝ) := by
  have h1 : (demand K) ^ 2 ≤ M := by
    have hd : demand K ≤ K := demand_le_K h.hK
    have h2 : (demand K) ^ 2 ≤ (demand K) ^ 4 :=
      Nat.pow_le_pow_right (demand_pos h.hK) (by norm_num)
    exact h2.trans ((Nat.pow_le_pow_left hd 4).trans (reg_K_pow_four_le_M h))
  have h1r : ((demand K : ℕ) : ℝ) ^ 2 ≤ (M : ℝ) := by exact_mod_cast h1
  exact Real.le_sqrt_of_sq_le h1r

/-- In the regime `Reg N M K`, any collision count `j` satisfying `j * M ≤ 4 * N^2` satisfies
`j ≤ sqrt M`. -/
theorem reg_le_sqrt_M_of_mul_le {N M K j : ℕ} (h : Reg N M K) (hjM : j * M ≤ 4 * N ^ 2) :
    (j : ℝ) ≤ Real.sqrt (M : ℝ) := by
  have hj4K : j ≤ 4 * K := by
    have h1 : j * M ≤ (4 * K) * M := by
      calc j * M ≤ 4 * N ^ 2 := hjM
        _ ≤ 4 * (M * K) := Nat.mul_le_mul_left 4 h.hM1
        _ = (4 * K) * M := by ring
    exact Nat.le_of_mul_le_mul_right h1 h.M_pos
  have h16K2 : 16 * K ^ 2 ≤ M := by
    have hK34 : K ^ 3 ≤ K ^ 4 := Nat.pow_le_pow_right h.hK (by norm_num)
    have hten : (10 * K ^ 2) ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left h.tenK2_le_N 2
    have hmul : (16 * K ^ 2) * K ≤ M * K := by
      calc (16 * K ^ 2) * K = 16 * K ^ 3 := by ring
        _ ≤ 100 * K ^ 4 := by
          calc 16 * K ^ 3 ≤ 100 * K ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
            _ ≤ 100 * K ^ 4 := Nat.mul_le_mul_left 100 hK34
        _ = (10 * K ^ 2) ^ 2 := by ring
        _ ≤ N ^ 2 := hten
        _ ≤ M * K := h.hM1
    exact Nat.le_of_mul_le_mul_right hmul (by have := h.hK; omega)
  have hj2 : j ^ 2 ≤ M := by
    calc j ^ 2 ≤ (4 * K) ^ 2 := Nat.pow_le_pow_left hj4K 2
      _ = 16 * K ^ 2 := by ring
      _ ≤ M := h16K2
  have hj2r : (j : ℝ) ^ 2 ≤ (M : ℝ) := by exact_mod_cast hj2
  exact Real.le_sqrt_of_sq_le hj2r

/-! ### 3. Derivation of `Cor2Lower (ProgAdm E)` from `H_LZ_Q`, `QSim`, and `ZeroQuery` -/

/-- Restriction of a query model to parameter pairs `(N, M)` that either satisfy `N < 100000` or
have some `K` with `U02C2.Reg N M K`. -/
def regRestrict (Adm : AlgModel) : AlgModel := fun N M T law =>
  Adm N M T law ∧ (100000 ≤ N → ∃ K : ℕ, Reg N M K)

/-- `ZeroQuery` is preserved under `regRestrict`. -/
theorem zeroQuery_regRestrict {Adm : AlgModel} (hZ : ZeroQuery Adm) :
    ZeroQuery (regRestrict Adm) :=
  fun N M law hA => hZ N M law hA.1

/-- Parameters of Corollary 2 with `100000 ≤ N` satisfy `U02C2.Reg N M K`. -/
theorem reg_of_cor2_params {N M K : ℕ} (hN : 100000 ≤ N) (hK : 1 ≤ K)
    (hKN : (K : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 5)) (hM : M = ⌈(N : ℝ) ^ 2 / (K : ℝ)⌉₊) :
    Reg N M K := by
  have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hK5 : K ^ 5 ≤ N ^ 2 := by
    have h1 : (K : ℝ) ^ (5 : ℕ) ≤ ((N : ℝ) ^ ((2 : ℝ) / 5)) ^ (5 : ℕ) :=
      pow_le_pow_left₀ hKr.le hKN 5
    have h2 : ((N : ℝ) ^ ((2 : ℝ) / 5)) ^ (5 : ℕ) = (N : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le,
        show ((2 : ℝ) / 5) * ((5 : ℕ) : ℝ) = 2 by norm_num, Real.rpow_two]
    exact_mod_cast h1.trans h2.le
  have hM1 : N ^ 2 ≤ M * K := by
    have : (N : ℝ) ^ 2 / (K : ℝ) ≤ (M : ℝ) := by rw [hM]; exact Nat.le_ceil _
    rw [div_le_iff₀ hKr] at this
    exact_mod_cast this
  have hM2 : M * K < N ^ 2 + K := by
    have : (M : ℝ) < (N : ℝ) ^ 2 / (K : ℝ) + 1 := by
      rw [hM]; exact Nat.ceil_lt_add_one (by positivity)
    have h2 : (M : ℝ) * (K : ℝ) < (N : ℝ) ^ 2 + (K : ℝ) := by
      calc (M : ℝ) * (K : ℝ) < ((N : ℝ) ^ 2 / (K : ℝ) + 1) * (K : ℝ) := by gcongr
        _ = (N : ℝ) ^ 2 + (K : ℝ) := by field_simp
    exact_mod_cast h2
  exact ⟨hN, hK, hK5, hM1, hM2⟩

/-- On the Corollary 2 parameter restriction `regRestrict (ProgAdm E)`, the quantum lower bound
`H_LZ_Q QAdm`, simulation `QSim QAdm E`, and `ZeroQuery (ProgAdm E)` yield the fixed-probability
collision lower bound over `N ≥ 100000`, absorbing `M < M₀` into the constant via `ZeroQuery`. -/
theorem fixedProb_regRestrict_of_Q {QAdm : AlgModel} {E : ProgEnv}
    (hQ : H_LZ_Q QAdm) (hS : QSim QAdm E) (hZ : ZeroQuery (ProgAdm E)) :
    ∃ c₀ : ℝ, LiuZhandry (regRestrict (ProgAdm E)) c₀ := by
  obtain ⟨c, hc, M₀, hbound⟩ := hQ
  set M₁ : ℕ := max M₀ 1
  have hM1 : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast le_max_right M₀ 1
  have hM1pos : (0 : ℝ) < (M₁ : ℝ) := lt_of_lt_of_le zero_lt_one hM1
  refine ⟨min c (1 / (4 * (M₁ : ℝ))), lt_min hc (by positivity), ?_⟩
  intro N M _ j T law hN hj hNM hjM hA hs
  have hX : 0 ≤ (j : ℝ) ^ ((2 : ℝ) / 3) * (M : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  by_cases hM : M₀ ≤ M
  · obtain ⟨K, hreg⟩ := hA.2 hN
    have hjsq : (j : ℝ) ≤ Real.sqrt (M : ℝ) := reg_le_sqrt_M_of_mul_le hreg hjM
    have hQA : QAdm N M T law := hS N M T law hA.1
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hX).trans
      (hbound N M j T law hM hj hjsq hQA hs)
  · push Not at hM
    have hT1 : 1 ≤ T := by
      by_contra hT
      have hT0 : T = 0 := by omega
      subst hT0
      have hcst := hZ N M law hA.1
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

/-- Corollary 2 lower bound in the program query model `ProgAdm E`, derived via
`U02C2.cor2_lower_of` from the restricted quantum collision lower bound `H_LZ_Q QAdm`,
the simulation hypothesis `QSim QAdm E`, and `ZeroQuery (ProgAdm E)`. -/
theorem lower_prog_of_Q {QAdm : AlgModel} {E : ProgEnv}
    (hQ : H_LZ_Q QAdm) (hS : QSim QAdm E) (hZ : ZeroQuery (ProgAdm E)) :
    Cor2Lower (ProgAdm E) := by
  obtain ⟨c₀, hLZ⟩ := fixedProb_regRestrict_of_Q hQ hS hZ
  obtain ⟨c₁, hc₁, hcor⟩ := cor2_lower_of (zeroQuery_regRestrict hZ) hLZ
  refine ⟨c₁, hc₁, ?_⟩
  intro N M K T _ law hN hK hKN hM hA hcorr
  exact hcor N M K T law hN hK hKN hM
    ⟨hA, fun hNbig => ⟨K, reg_of_cor2_params hNbig hK hKN hM⟩⟩ hcorr

/-- Lower-bound interface `U02C9.I_Lower E` from `H_LZ_Q QAdm` and `QSim QAdm E`. -/
theorem i_lower_prog_of_Q {QAdm : AlgModel} {E : ProgEnv}
    (hQ : H_LZ_Q QAdm) (hS : QSim QAdm E) : I_Lower E :=
  ⟨zeroQuery_progAdm E, lower_prog_of_Q hQ hS (zeroQuery_progAdm E)⟩

/-! ### 4. Failing case: cost-1 collision-list environment -/

/-- Execution environment in which `GQ.read D` returns the full collision table `table D f` at
query cost `1`, while all other query constructors are input-independent at cost `0`. -/
noncomputable def cheatEnv : ProgEnv where
  ans N M f q := match q with
    | .lvl _ => PMF.pure none
    | .test _ _ => PMF.pure false
    | .setup _ _ => PMF.pure ()
    | .grover _ _ => PMF.pure (∅ : Finset (Fin M × Finset (Fin N)))
    | .cert _ _ _ => PMF.pure none
    | .read D => PMF.pure (table D f)
  cost _ _ q := match q with
    | .read _ => 1
    | _ => 0
  zero_indep _ _ q hq _ _ := by
    cases q with
    | read _ => simp at hq
    | lvl _ => rfl
    | test _ _ => rfl
    | setup _ _ => rfl
    | grover _ _ => rfl
    | cert _ _ _ => rfl

/-- In `cheatEnv`, a single `GQ.read Finset.univ` query computes `U02C2.classes f` with
probability `1` at query cost `1`. -/
theorem cheatEnv_one_query (N M : ℕ) :
    ProgAdm cheatEnv N M 1 (fun f : Fin N → Fin M => PMF.pure (U02C2.classes f)) ∧
    ∀ f : Fin N → Fin M,
      (2 : ℝ) / 3 ≤ ((PMF.pure (U02C2.classes f) : PMF (Out N)) (U02C2.classes f)).toReal := by
  refine ⟨⟨Prog.query (GQ.read Finset.univ) (fun T => Prog.pure (T.image Prod.snd)), ?_, ?_⟩, ?_⟩
  · refine CostLE.query (GQ.read Finset.univ) _ 1 ?_ fun _ => CostLE.pure _ _
    simp [cheatEnv]
  · intro f
    rw [lawOut_query]
    change PMF.pure (U02C2.classes f) =
      (PMF.pure (table (Finset.univ : Finset (Fin N)) f)).bind
        (fun T => PMF.pure (T.image Prod.snd))
    rw [PMF.pure_bind, table_image_snd]
  · intro f
    simp [PMF.pure_apply]; norm_num

/-- `Cor2Lower (ProgAdm cheatEnv)` fails: one query suffices for arbitrarily large `N` at
`K = 1, M = N^2`. -/
theorem cheatEnv_not_cor2 : ¬ Cor2Lower (ProgAdm cheatEnv) := by
  rintro ⟨c₁, hc₁, hbound⟩
  let N : ℕ := max 2 (⌈1 / c₁ ^ 3⌉₊ + 1)
  let M : ℕ := N ^ 2
  have hN2 : 2 ≤ N := le_max_left _ _
  have hNpos : 0 < N := by omega
  have hMpos : 0 < M := Nat.pow_pos hNpos
  have : NeZero M := ⟨Nat.pos_iff_ne_zero.1 hMpos⟩
  have hK1 : ((1 : ℕ) : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 5) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    rw [Nat.cast_one]
    simpa using Real.one_le_rpow hN1 (by norm_num : (0 : ℝ) ≤ 2 / 5)
  have hMceil : M = ⌈(N : ℝ) ^ 2 / ((1 : ℕ) : ℝ)⌉₊ := by
    rw [Nat.cast_one, div_one, ← Nat.cast_pow, Nat.ceil_natCast]
  have h1 := hbound N M 1 1 (fun f => PMF.pure (U02C2.classes f)) hN2 le_rfl hK1 hMceil
    (cheatEnv_one_query N M).1 (fun f _ => (cheatEnv_one_query N M).2 f)
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at h1
  have hcube : (c₁ * (N : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 ≤ (1 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h1 3
  have hNcube : ((N : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = (N : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      show ((2 : ℝ) / 3) * ((3 : ℕ) : ℝ) = 2 by norm_num, Real.rpow_two]
  rw [mul_pow, hNcube, one_pow] at hcube
  have hNgt : 1 / c₁ ^ 3 < (N : ℝ) := by
    have hceil : 1 / c₁ ^ 3 ≤ (⌈1 / c₁ ^ 3⌉₊ : ℝ) := Nat.le_ceil _
    have hle : (⌈1 / c₁ ^ 3⌉₊ + 1 : ℕ) ≤ N := le_max_right _ _
    have hler : ((⌈1 / c₁ ^ 3⌉₊ : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast hle
    linarith
  have hNleN2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    nlinarith
  have hc3pos : (0 : ℝ) < c₁ ^ 3 := by positivity
  have hgt1 : 1 < c₁ ^ 3 * (N : ℝ) ^ 2 := by
    have hlt : 1 / c₁ ^ 3 < (N : ℝ) ^ 2 := lt_of_lt_of_le hNgt hNleN2
    have := mul_lt_mul_of_pos_left hlt hc3pos
    have hmul : c₁ ^ 3 * (1 / c₁ ^ 3) = 1 := by field_simp
    linarith
  linarith

/-- For every quantum query model `QAdm` satisfying `H_LZ_Q QAdm`, the cost-1 collision-list
environment `cheatEnv` violates `QSim QAdm cheatEnv`. -/
theorem cheatEnv_not_QSim {QAdm : AlgModel} (hQ : H_LZ_Q QAdm) : ¬ QSim QAdm cheatEnv :=
  fun hS => cheatEnv_not_cor2 (lower_prog_of_Q hQ hS (zeroQuery_progAdm cheatEnv))

/-- Summary of the failing case: `cheatEnv` satisfies `ZeroQuery` and has a 1-query exact
collision-listing algorithm for all `N, M`, so it violates `Cor2Lower`, `H_LZ_Q`, and
`QSim QAdm cheatEnv` for every `QAdm` satisfying `H_LZ_Q QAdm`. -/
theorem cheatEnv_fails_QSim_and_cor2 :
    ZeroQuery (ProgAdm cheatEnv) ∧
    (∀ N M : ℕ, ProgAdm cheatEnv N M 1 (fun f => PMF.pure (U02C2.classes f))) ∧
    ¬ Cor2Lower (ProgAdm cheatEnv) ∧
    ¬ H_LZ_Q (ProgAdm cheatEnv) ∧
    ∀ QAdm : AlgModel, H_LZ_Q QAdm → ¬ QSim QAdm cheatEnv :=
  ⟨zeroQuery_progAdm cheatEnv,
   fun N M => (cheatEnv_one_query N M).1,
   cheatEnv_not_cor2,
   fun hQ => cheatEnv_not_QSim hQ (fun _ _ _ _ h => h),
   fun _ hQ => cheatEnv_not_QSim hQ⟩

/-! ### 5. Non-vacuity via `revealEnv` -/

/-- Non-trivial query model instance given by `ProgAdm revealEnv`. -/
def QAdm_reveal : AlgModel := ProgAdm revealEnv

/-- `revealEnv` trivially satisfies `QSim QAdm_reveal revealEnv`. -/
theorem QSim_revealEnv : QSim QAdm_reveal revealEnv := fun _ _ _ _ h => h

/-- `H_LZ_Q QAdm_reveal` holds by restricting `U02C9.H_LZ_revealEnv` to `p₀ = 1 / 42` and
`j ≤ sqrt M`. -/
theorem H_LZ_Q_revealEnv : H_LZ_Q QAdm_reveal := by
  obtain ⟨c, M₀, hc, hbound⟩ := H_LZ_revealEnv (1 / 42) (by norm_num)
  exact ⟨c, hc, M₀, fun N M _ j T law hM hj _ hA hs => hbound N M j T law hM hj hA hs⟩

/-- Instantiation of `lower_prog_of_Q` on `QAdm_reveal` and `revealEnv`. -/
theorem cor2_lower_revealEnv_of_Q : Cor2Lower (ProgAdm revealEnv) :=
  lower_prog_of_Q H_LZ_Q_revealEnv QSim_revealEnv (zeroQuery_progAdm revealEnv)

/-- Joint non-vacuity of `lower_prog_of_Q`: `QAdm_reveal` and `revealEnv` satisfy `H_LZ_Q`,
`QSim`, `ZeroQuery`, and `Cor2Lower`; `ProgAdm revealEnv` contains a correct listing algorithm at
`N = 4, K = 1, M = 16, T = 4`; `QAdm_reveal` contains a `2`-query algorithm outside
`U02C2.fullModel`; and `QAdm_reveal` is non-trivial (it excludes a `1`-query law of `cheatEnv`). -/
theorem lower_prog_of_Q_nonvac :
    H_LZ_Q QAdm_reveal ∧
    QSim QAdm_reveal revealEnv ∧
    ZeroQuery (ProgAdm revealEnv) ∧
    Cor2Lower (ProgAdm revealEnv) ∧
    (∃ (N M K T : ℕ) (_ : NeZero M) (law : (Fin N → Fin M) → PMF (Out N)),
      2 ≤ N ∧ 1 ≤ K ∧ (K : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 5) ∧ M = ⌈(N : ℝ) ^ 2 / K⌉₊ ∧
      ProgAdm revealEnv N M T law ∧
      ∀ f, Promised K f → (2 : ℝ) / 3 ≤ (law f (U02C2.classes f)).toReal) ∧
    (∃ law : (Fin 100 → Fin 100) → PMF (Out 100),
      QAdm_reveal 100 100 2 law ∧ ¬ U02C2.fullModel 100 100 2 law) ∧
    (∃ (N M T : ℕ) (law : (Fin N → Fin M) → PMF (Out N)),
      ProgAdm cheatEnv N M T law ∧ ¬ QAdm_reveal N M T law) := by
  refine ⟨H_LZ_Q_revealEnv, QSim_revealEnv, zeroQuery_progAdm revealEnv, cor2_lower_revealEnv_of_Q,
    ?_, revealEnv_sublinear_witness, ?_⟩
  · refine ⟨4, 16, 1, 4, ⟨by norm_num⟩, fun f => PMF.pure (U02C2.classes f), by norm_num, le_rfl,
      ?_, ?_, (revealEnv_scan_alg 4 16).1, fun f _ => (revealEnv_scan_alg 4 16).2 f⟩
    · simpa using Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) ≤ 2 / 5)
    · norm_num
  · have hnotSim : ¬ QSim QAdm_reveal cheatEnv := cheatEnv_not_QSim H_LZ_Q_revealEnv
    unfold QSim at hnotSim
    push Not at hnotSim
    exact hnotSim

end U02C9Q
