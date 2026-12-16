import Mathlib
import TupA
import TupC1Enc
/-! Table rows 1-7 (k=5,6 and 4): certified time bounds

Statements. With `lg2 x = log x / log 2`, `capExp c = (1/2) lg2 (1 - c^2)` and
`wedgeExp ca cb ct = (1/2) lg2 (1 - (ca^2 + cb^2 - 2 ca cb ct)/(1 - ct^2))` (cap and wedge volume exponents),
`timeK m ts cs` is the cost exponent `max(l + m, l + S + max(T0 - S, T1 - S + 2 c_2)/2)` of README Section 2 for the
chain cosines `ts` and bucket cosines `cs`, with the completion costs `c_i` of `completeCost`, and
`memExp ts = -(sum_i p(t_i))/(k-1)`. `RowCert M T ts cs` says: the levels are admissible (`LevelsOK`), the chain
closes (`ChainOK`: all `|s_i|^2 > 0` and `|s_k| <= 1`), `memExp ts <= M`, the cost formula is in its regime
(`CostRegime`: at most one completion per prefix in expectation), and `timeK (memExp ts) ts cs <= T`.
Theorems `row1` ... `row7`: `RowCert M T ts cs` for the seven rows `m = 0.1625, 0.1650, 0.1675` (k = 6),
`0.1700, 0.1725, 0.1750` (k = 5), `0.1775` (k = 4) of the table, with `T` the listed time plus `10^-6`, and the
configurations of the table with the chain cosines given to seven decimals (so that `|s_k| <= 1` and the memory
bound hold exactly). `rowN_content`: the bound of row N cannot be lowered by `10^-5`. `k3_instance`: the same
formula gives a value in (0.2806, 0.2807] at the table entry for `k = 3`, memory 0.19. No hypothesis is used:
the cost formula is a definition here; its derivation from the algorithm of [1, Sections 2.3.3, 3.3, 4] is the
hypothesis `NestedSearchCost` of the assembly, not needed for this arithmetic.
Method: rational interval enclosures of `log` (artanh series with a geometric tail bound, module `TupC1Enc`) and
of `log 2` (Mathlib `Real.log_two_near_10`), interval mirror of the cost formula, soundness proved once
(`rowCheck_sound`), each row closed by `decide +kernel` on the rational check. -/


namespace TupC1

/-! ## Definitions (statements) -/

/-- Base 2 logarithm. -/
noncomputable def lg2 (x : ℝ) : ℝ := Real.log x / Real.log 2

/-- Cap exponent `p(c) = log2(sin a)` for `cos a = c`, that is `(1/2) log2 (1 - c^2)`
(volume exponent of a spherical cap, the quantity `p` of the README, Section 1). -/
noncomputable def capExp (c : ℝ) : ℝ := (1 / 2) * lg2 (1 - c ^ 2)

/-- Wedge exponent `W(ca, cb | ct) = (1/2) log2 (1 - g^2)` with
`g^2 = (ca^2 + cb^2 - 2 ca cb ct) / (1 - ct^2)` (wedge volume exponent of the README, Section 1;. -/
noncomputable def wedgeExp (ca cb ct : ℝ) : ℝ :=
  (1 / 2) * lg2 (1 - (ca ^ 2 + cb ^ 2 - 2 * ca * cb * ct) / (1 - ct ^ 2))

/-- Exponents `p(a_i)` of the levels, from the list `cs` of the cosines `cos a_i` of the bucket angles. -/
noncomputable def capList : List ℝ → List ℝ
  | [] => []
  | c :: cs => capExp c :: capList cs

/-- Exponents `W(t_i, a_i | a_i)` of the levels (`ts`: chain cosines `cos t_i`, `cs`: `cos a_i`). -/
noncomputable def wlList : List ℝ → List ℝ → List ℝ
  | t :: ts, c :: cs => wedgeExp t c c :: wlList ts cs
  | _, _ => []

/-- Exponents `W(a_i, a_i | t_i)` of the levels. -/
noncomputable def waList : List ℝ → List ℝ → List ℝ
  | t :: ts, c :: cs => wedgeExp c c t :: waList ts cs
  | _, _ => []

/-- `sum_i (p(a_i) - W(a_i, a_i | t_i))`, the exponent `ell` of the number of repetitions. -/
noncomputable def diffSum : List ℝ → List ℝ → ℝ
  | p :: ps, w :: ws => (p - w) + diffSum ps ws
  | _, _ => 0

/-- Cost exponent of completing a prefix of the chain (README Section 2, `c_i`), given the exponents
`p(a_j)` (`P`) and `W(t_j, a_j | a_j)` (`Wl`) of the levels after the current one:
`c_{k-1} = (m + p(a_{k-1}))/2`, and
`c_i = max(0, m + W(t_i, a_i | a_i))/2 + max(m + p(a_i), 2 c_{i+1})/2` in between. -/
noncomputable def completeCost (m : ℝ) : List ℝ → List ℝ → ℝ
  | p :: q :: ps, w :: ws =>
      (1 / 2) * max (m + w) 0 + max ((1 / 2) * (m + p)) (completeCost m (q :: ps) ws)
  | [p], _ => (1 / 2) * (m + p)
  | _, _ => 0

/-- Solutions per repetition, `S = max(0, m - ell)`. -/
noncomputable def solPerRep (m : ℝ) (P Wa : List ℝ) : ℝ := max 0 (m - diffSum P Wa)

/-- The time exponent `max(ell + m, ell + S + max(T0 - S, T1 - S + 2 c_2)/2)` of README Section 2, written with
`T0 = 2m + p(a_1)` and `pref0 = 2m + W(t_1, a_1 | a_1)` (`= T1`) as
`max((T0 - S)/2, (pref0 - S)/2 + c_2)`. The lists are the level exponents (`P`, `Wl`, `Wa`). -/
noncomputable def timeCore (m : ℝ) (P Wl Wa : List ℝ) : ℝ :=
  match P, Wl with
  | p0 :: Pt, w0 :: Wt =>
      max (diffSum P Wa + m)
        (diffSum P Wa + solPerRep m P Wa +
          max ((1 / 2) * ((2 * m + p0) - solPerRep m P Wa))
            ((1 / 2) * ((2 * m + w0) - solPerRep m P Wa) + completeCost m Pt Wt))
  | _, _ => 0

/-- Time exponent of the nested search with one product code per level, at memory exponent `m`, chain cosines
`ts` and bucket cosines `cs`. -/
noncomputable def timeK (m : ℝ) (ts cs : List ℝ) : ℝ :=
  timeCore m (capList cs) (wlList ts cs) (waList ts cs)

/-- Sum of the cap exponents `p(t_i)` of the chain. -/
noncomputable def capSum : List ℝ → ℝ
  | [] => 0
  | t :: ts => capExp t + capSum ts

/-- Memory exponent of a `k`-chain, `m = -(sum_i p(t_i))/(k-1)` (README Section 1). -/
noncomputable def memExp (ts : List ℝ) : ℝ := -(capSum ts) / ts.length

/-- One step of the chain: `|s_{i+1}|^2 = |s_i|^2 + 1 - 2 |s_i| cos t_i`. -/
noncomputable def chainStep (t s2 : ℝ) : ℝ := s2 + 1 - 2 * Real.sqrt s2 * t

/-- All squared lengths `|s_i|^2` of the chain (started at `|s_1|^2 = 1`) are positive. -/
def ChainPos : List ℝ → ℝ → Prop
  | [], _ => True
  | t :: ts, s2 => 0 < chainStep t s2 ∧ ChainPos ts (chainStep t s2)

/-- The final squared length `|s_k|^2`. -/
noncomputable def chainEnd : List ℝ → ℝ → ℝ
  | [], s2 => s2
  | t :: ts, s2 => chainEnd ts (chainStep t s2)

/-- The chain closes: positive intermediate lengths and `|s_k| <= 1`. -/
def ChainOK (ts : List ℝ) : Prop := ChainPos ts 1 ∧ chainEnd ts 1 ≤ 1

/-- Admissibility of the levels: `0 < cos a_i < 1`, `0 < cos t_i < 1`, the wedge condition
`theta <= 2 alpha` (equivalent to `2 cos(a_i)^2 - 1 <= cos t_i`, since `cos (2 alpha) = 2 cos^2 alpha - 1`),
and `g^2 < 1` for both wedges, so that all wedge exponents are finite. -/
def LevelsOK : List ℝ → List ℝ → Prop
  | t :: ts, c :: cs =>
      (0 < c ∧ c < 1 ∧ 0 < t ∧ t < 1 ∧ 2 * c ^ 2 - 1 ≤ t ∧
        (t ^ 2 + c ^ 2 - 2 * t * c * c) / (1 - c ^ 2) < 1 ∧
        (c ^ 2 + c ^ 2 - 2 * c * c * t) / (1 - t ^ 2) < 1) ∧ LevelsOK ts cs
  | [], [] => True
  | _, _ => False

/-- `0 <= m + x` for every cap exponent `x` of the list. -/
def allNonneg (m : ℝ) : List ℝ → Prop
  | [] => True
  | x :: xs => 0 ≤ m + x ∧ allNonneg m xs

/-- At most one completion per prefix in expectation: `S <= pref_j` for every level `j` but the last, where
`pref_{j+1} = pref_j + m + W(t_{j+1}, a_{j+1} | a_{j+1})`. -/
def compOK (S pref m : ℝ) : List ℝ → Prop
  | [] => True
  | w :: ws => S ≤ pref ∧ compOK S (pref + m + w) m ws

/-- The regime in which the cost formula holds (README Section 2: "the formula is used when a prefix has at most
one completion in expectation"): at least two levels,
`m + p(a_i) >= 0` for all `i`, `m + W(t_1, a_1 | a_1) >= 0`, and the completion counts are at most one. -/
def CostRegime (m : ℝ) (P Wl Wa : List ℝ) : Prop :=
  match P, Wl with
  | _ :: _ :: _, w0 :: wt =>
      allNonneg m P ∧ 0 ≤ m + w0 ∧ compOK (solPerRep m P Wa) (2 * m + w0) m wt
  | _, _ => False

/-- A certified table row: the configuration `(ts, cs)` is admissible, its chain closes, its memory exponent is
at most `M`, the cost formula is in its regime, and the time exponent at that memory is at most `T`. -/
structure RowCert (M T : ℝ) (ts cs : List ℝ) : Prop where
  levels : LevelsOK ts cs
  chain : ChainOK ts
  mem : memExp ts ≤ M
  regime : CostRegime (memExp ts) (capList cs) (wlList ts cs) (waList ts cs)
  time : timeK (memExp ts) ts cs ≤ T


open IV

/-! ## Interval mirror -/

def MemL : List ℝ → List IV → Prop
  | [], [] => True
  | x :: xs, I :: Is => IV.Mem x I ∧ MemL xs Is
  | _, _ => False

lemma Mem.congr {x y : ℝ} {I : IV} (h : x = y) (hy : IV.Mem y I) : IV.Mem x I := h ▸ hy

lemma scale_mem' {x : ℝ} {a : IV} (r : ℚ) (r' : ℝ) (hr : (r : ℝ) = r') (hx : IV.Mem x a) :
    IV.Mem (r' * x) (IV.scale r a) := hr ▸ IV.scale_mem r hx

/-- Enclosure of the cap exponent of a rational cosine. -/
def capEnc (c : ℚ) : IV := (lg2EncR (1 - c ^ 2) 14).scale (1 / 2)

/-- Enclosure of the wedge exponent of rational cosines. -/
def wedgeEnc (ca cb ct : ℚ) : IV :=
  (lg2EncR (1 - (ca ^ 2 + cb ^ 2 - 2 * ca * cb * ct) / (1 - ct ^ 2)) 14).scale (1 / 2)

lemma capEnc_mem (c : ℚ) (h : 0 < 1 - c ^ 2) : IV.Mem (capExp (c : ℝ)) (capEnc c) := by
  have := lg2EncR_mem (1 - c ^ 2) h 14
  have h2 := scale_mem' (1 / 2) (1 / 2) (by norm_num) this
  refine Mem.congr ?_ h2
  unfold capExp lg2
  push_cast
  rfl

lemma wedgeEnc_mem (ca cb ct : ℚ) (h : 0 < 1 - (ca ^ 2 + cb ^ 2 - 2 * ca * cb * ct) / (1 - ct ^ 2)) :
    IV.Mem (wedgeExp (ca : ℝ) cb ct) (wedgeEnc ca cb ct) := by
  have := lg2EncR_mem _ h 14
  have h2 := scale_mem' (1 / 2) (1 / 2) (by norm_num) this
  refine Mem.congr ?_ h2
  unfold wedgeExp lg2
  push_cast
  rfl


/-- Cast of a list of rationals to reals. -/
def qcast : List ℚ → List ℝ
  | [] => []
  | x :: xs => (x : ℝ) :: qcast xs

/-- Rational check of the level conditions (`LevelsOK`). -/
def levelsCheckQ : List ℚ → List ℚ → Bool
  | t :: ts, c :: cs =>
      decide (0 < c ∧ c < 1 ∧ 0 < t ∧ t < 1 ∧ 2 * c ^ 2 - 1 ≤ t ∧
        (t ^ 2 + c ^ 2 - 2 * t * c * c) / (1 - c ^ 2) < 1 ∧
        (c ^ 2 + c ^ 2 - 2 * c * c * t) / (1 - t ^ 2) < 1) && levelsCheckQ ts cs
  | [], [] => true
  | _, _ => false

def ivCap : List ℚ → List IV
  | [] => []
  | c :: cs => capEnc c :: ivCap cs

def ivWl : List ℚ → List ℚ → List IV
  | t :: ts, c :: cs => wedgeEnc t c c :: ivWl ts cs
  | _, _ => []

def ivWa : List ℚ → List ℚ → List IV
  | t :: ts, c :: cs => wedgeEnc c c t :: ivWa ts cs
  | _, _ => []

def ivCapSum : List ℚ → IV
  | [] => IV.const 0
  | t :: ts => (capEnc t).add (ivCapSum ts)

def ivMem (ts : List ℚ) : IV := (ivCapSum ts).scale (-1 / ts.length)

lemma levelsCheckQ_sound : ∀ (ts cs : List ℚ), levelsCheckQ ts cs = true →
    LevelsOK (qcast ts) (qcast cs)
  | [], [], _ => trivial
  | [], _ :: _, h => by simp [levelsCheckQ] at h
  | _ :: _, [], h => by simp [levelsCheckQ] at h
  | t :: ts, c :: cs, h => by
    simp only [levelsCheckQ, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8⟩ := h
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, levelsCheckQ_sound ts cs h8⟩
    · exact_mod_cast h1
    · exact_mod_cast h2
    · exact_mod_cast h3
    · exact_mod_cast h4
    · exact_mod_cast h5
    · exact_mod_cast h6
    · exact_mod_cast h7

lemma one_sub_sq_pos {t : ℚ} (h3 : 0 < t) (h4 : t < 1) : 0 < 1 - t ^ 2 := by nlinarith

lemma wedge_arg_pos {t c : ℚ} (h2 : c < 1) (h1 : 0 < c) (h6 : (t ^ 2 + c ^ 2 - 2 * t * c * c) / (1 - c ^ 2) < 1) :
    0 < 1 - (t ^ 2 + c ^ 2 - 2 * t * c * c) / (1 - c ^ 2) := by linarith

lemma wedge_arg_pos2 {t c : ℚ}
    (h6 : (c ^ 2 + c ^ 2 - 2 * c * c * t) / (1 - t ^ 2) < 1) :
    0 < 1 - (c ^ 2 + c ^ 2 - 2 * c * c * t) / (1 - t ^ 2) := by linarith

lemma qcast_length : ∀ ts : List ℚ, (qcast ts).length = ts.length
  | [] => rfl
  | a :: l => by simp [qcast, qcast_length l]

lemma memL_cap : ∀ (ts cs : List ℚ), levelsCheckQ ts cs = true →
    MemL (capList (qcast cs)) (ivCap cs)
  | [], [], _ => trivial
  | [], _ :: _, h => by simp [levelsCheckQ] at h
  | _ :: _, [], h => by simp [levelsCheckQ] at h
  | t :: ts, c :: cs, h => by
    simp only [levelsCheckQ, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8⟩ := h
    simp only [qcast, capList, ivCap, MemL]
    exact ⟨capEnc_mem c (one_sub_sq_pos h1 h2), memL_cap ts cs h8⟩

lemma memL_wl : ∀ (ts cs : List ℚ), levelsCheckQ ts cs = true →
    MemL (wlList (qcast ts) (qcast cs)) (ivWl ts cs)
  | [], [], _ => trivial
  | [], _ :: _, h => by simp [levelsCheckQ] at h
  | _ :: _, [], h => by simp [levelsCheckQ] at h
  | t :: ts, c :: cs, h => by
    simp only [levelsCheckQ, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8⟩ := h
    simp only [qcast, wlList, ivWl, MemL]
    exact ⟨wedgeEnc_mem t c c (wedge_arg_pos h2 h1 h6), memL_wl ts cs h8⟩

lemma memL_wa : ∀ (ts cs : List ℚ), levelsCheckQ ts cs = true →
    MemL (waList (qcast ts) (qcast cs)) (ivWa ts cs)
  | [], [], _ => trivial
  | [], _ :: _, h => by simp [levelsCheckQ] at h
  | _ :: _, [], h => by simp [levelsCheckQ] at h
  | t :: ts, c :: cs, h => by
    simp only [levelsCheckQ, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8⟩ := h
    simp only [qcast, waList, ivWa, MemL]
    exact ⟨wedgeEnc_mem c c t (wedge_arg_pos2 h7), memL_wa ts cs h8⟩

lemma capSum_mem : ∀ (ts cs : List ℚ), levelsCheckQ ts cs = true →
    IV.Mem (capSum (qcast ts)) (ivCapSum ts)
  | [], [], _ => by simp [qcast, capSum, ivCapSum, IV.Mem, IV.const]
  | [], _ :: _, h => by simp [levelsCheckQ] at h
  | _ :: _, [], h => by simp [levelsCheckQ] at h
  | t :: ts, c :: cs, h => by
    simp only [levelsCheckQ, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8⟩ := h
    have := IV.add_mem (capEnc_mem t (one_sub_sq_pos h3 h4)) (capSum_mem ts cs h8)
    simp only [qcast, capSum, ivCapSum]
    exact this

lemma memExp_mem (ts cs : List ℚ) (h : levelsCheckQ ts cs = true) :
    IV.Mem (memExp (qcast ts)) (ivMem ts) := by
  have h1 := IV.scale_mem (-1 / (ts.length : ℚ)) (capSum_mem ts cs h)
  refine Mem.congr ?_ h1
  unfold memExp
  rw [qcast_length]
  push_cast
  ring


def ivDiffSum : List IV → List IV → IV
  | p :: ps, w :: ws => (p.sub w).add (ivDiffSum ps ws)
  | _, _ => IV.const 0

lemma zero_mem : IV.Mem 0 (IV.const 0) := by simp [IV.Mem, IV.const]

lemma diffSum_mem : ∀ (P Wa : List ℝ) (PI WI : List IV), MemL P PI → MemL Wa WI →
    IV.Mem (diffSum P Wa) (ivDiffSum PI WI)
  | [], Wa, PI, WI, hP, hW => by
    cases PI with
    | nil => simpa [diffSum, ivDiffSum] using zero_mem
    | cons I Is => simp [MemL] at hP
  | p :: ps, Wa, PI, WI, hP, hW => by
    cases PI with
    | nil => simp [MemL] at hP
    | cons I Is =>
      cases Wa with
      | nil =>
        cases WI with
        | nil => simpa [diffSum, ivDiffSum] using zero_mem
        | cons J Js => simp [MemL] at hW
      | cons w ws =>
        cases WI with
        | nil => simp [MemL] at hW
        | cons J Js =>
          obtain ⟨hp, hps⟩ := hP
          obtain ⟨hw, hws⟩ := hW
          simp only [diffSum, ivDiffSum]
          exact add_mem (sub_mem hp hw) (diffSum_mem ps ws Is Js hps hws)

def ivCompleteCost (m : IV) : List IV → List IV → IV
  | p :: q :: ps, w :: ws =>
      (((m.add w).mx (IV.const 0)).scale (1 / 2)).add
        (((m.add p).scale (1 / 2)).mx (ivCompleteCost m (q :: ps) ws))
  | [p], _ => (m.add p).scale (1 / 2)
  | _, _ => IV.const 0

lemma completeCost_mem {m : ℝ} {mI : IV} (hm : IV.Mem m mI) :
    ∀ (P Wl : List ℝ) (PI WI : List IV), MemL P PI → MemL Wl WI →
      IV.Mem (completeCost m P Wl) (ivCompleteCost mI PI WI)
  | [], Wl, PI, WI, hP, hW => by
    cases PI with
    | nil => simpa [completeCost, ivCompleteCost] using zero_mem
    | cons I Is => simp [MemL] at hP
  | [p], Wl, PI, WI, hP, hW => by
    cases PI with
    | nil => simp [MemL] at hP
    | cons I Is =>
      cases Is with
      | nil =>
        obtain ⟨hp, _⟩ := hP
        simp only [completeCost, ivCompleteCost]
        exact scale_mem' (1 / 2) (1 / 2) (by norm_num) (add_mem hm hp)
      | cons J Js => simp [MemL] at hP
  | p :: q :: ps, Wl, PI, WI, hP, hW => by
    cases PI with
    | nil => simp [MemL] at hP
    | cons I Is =>
      cases Is with
      | nil => simp [MemL] at hP
      | cons J Js =>
        cases Wl with
        | nil =>
          cases WI with
          | nil => simpa [completeCost, ivCompleteCost] using zero_mem
          | cons K Ks => simp [MemL] at hW
        | cons w ws =>
          cases WI with
          | nil => simp [MemL] at hW
          | cons K Ks =>
            obtain ⟨hp, hq, hps⟩ := hP
            obtain ⟨hw, hws⟩ := hW
            simp only [completeCost, ivCompleteCost]
            have ih := completeCost_mem hm (q :: ps) ws (J :: Js) Ks ⟨hq, hps⟩ hws
            exact add_mem (scale_mem' (1 / 2) (1 / 2) (by norm_num) (mx_mem (add_mem hm hw) zero_mem))
              (mx_mem (scale_mem' (1 / 2) (1 / 2) (by norm_num) (add_mem hm hp)) ih)

def ivSol (m : IV) (P Wa : List IV) : IV := (IV.const 0).mx (m.sub (ivDiffSum P Wa))

lemma solPerRep_mem {m : ℝ} {mI : IV} (hm : IV.Mem m mI) {P Wa : List ℝ} {PI WI : List IV}
    (hP : MemL P PI) (hW : MemL Wa WI) : IV.Mem (solPerRep m P Wa) (ivSol mI PI WI) := by
  unfold solPerRep ivSol
  exact mx_mem zero_mem (sub_mem hm (diffSum_mem P Wa PI WI hP hW))

def ivTimeCore (m : IV) (P Wl Wa : List IV) : IV :=
  match P, Wl with
  | p0 :: Pt, w0 :: Wt =>
      (((ivDiffSum P Wa).add m)).mx
        (((ivDiffSum P Wa).add (ivSol m P Wa)).add
          (((((m.scale 2).add p0).sub (ivSol m P Wa)).scale (1 / 2)).mx
            (((((m.scale 2).add w0).sub (ivSol m P Wa)).scale (1 / 2)).add (ivCompleteCost m Pt Wt))))
  | _, _ => IV.const 0

lemma timeCore_mem {m : ℝ} {mI : IV} (hm : IV.Mem m mI) (P Wl Wa : List ℝ) (PI WI AI : List IV)
    (hP : MemL P PI) (hW : MemL Wl WI) (hA : MemL Wa AI) :
    IV.Mem (timeCore m P Wl Wa) (ivTimeCore mI PI WI AI) := by
  cases P with
  | nil =>
    cases PI with
    | nil => simpa [timeCore, ivTimeCore] using zero_mem
    | cons I Is => simp [MemL] at hP
  | cons p Pt =>
    cases PI with
    | nil => simp [MemL] at hP
    | cons I Is =>
      cases Wl with
      | nil =>
        cases WI with
        | nil => simpa [timeCore, ivTimeCore] using zero_mem
        | cons J Js => simp [MemL] at hW
      | cons w Wt =>
        cases WI with
        | nil => simp [MemL] at hW
        | cons J Js =>
          have hP' := hP
          have hW' := hW
          obtain ⟨hp, hPt⟩ := hP
          obtain ⟨hw, hWt⟩ := hW
          have hell := diffSum_mem (p :: Pt) Wa (I :: Is) AI hP' hA
          have hS := solPerRep_mem hm hP' hA
          have hcc := completeCost_mem hm Pt Wt Is Js hPt hWt
          have hm2 : IV.Mem (2 * m) (IV.scale 2 mI) := scale_mem' 2 2 (by norm_num) hm
          simp only [timeCore, ivTimeCore]
          exact mx_mem (add_mem hell hm)
            (add_mem (add_mem hell hS)
              (mx_mem (scale_mem' (1 / 2) (1 / 2) (by norm_num) (sub_mem (add_mem hm2 hp) hS))
                (add_mem (scale_mem' (1 / 2) (1 / 2) (by norm_num) (sub_mem (add_mem hm2 hw) hS)) hcc)))


/-! Regime of the cost formula -/

def ivAllNonneg (m : IV) : List IV → Bool
  | [] => true
  | x :: xs => decide (0 ≤ (m.add x).lo) && ivAllNonneg m xs

lemma allNonneg_mem {m : ℝ} {mI : IV} (hm : IV.Mem m mI) :
    ∀ (P : List ℝ) (PI : List IV), MemL P PI → ivAllNonneg mI PI = true → allNonneg m P
  | [], PI, hP, _ => trivial
  | p :: ps, PI, hP, h => by
    cases PI with
    | nil => simp [MemL] at hP
    | cons I Is =>
      obtain ⟨hp, hps⟩ := hP
      simp only [ivAllNonneg, Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨?_, allNonneg_mem hm ps Is hps h.2⟩
      have := (add_mem hm hp).1
      have h0 : (0 : ℝ) ≤ (((mI.add I).lo : ℚ) : ℝ) := by exact_mod_cast h.1
      linarith

def ivCompOK (S : IV) : IV → IV → List IV → Bool
  | _, _, [] => true
  | pref, m, w :: ws => decide (S.hi ≤ pref.lo) && ivCompOK S ((pref.add m).add w) m ws

lemma compOK_mem {S : ℝ} {SI : IV} (hS : IV.Mem S SI) {m : ℝ} {mI : IV} (hm : IV.Mem m mI) :
    ∀ (Wt : List ℝ) (WI : List IV) (pref : ℝ) (prefI : IV), IV.Mem pref prefI → MemL Wt WI →
      ivCompOK SI prefI mI WI = true → compOK S pref m Wt
  | [], WI, pref, prefI, hpref, hW, h => trivial
  | w :: ws, WI, pref, prefI, hpref, hW, h => by
    cases WI with
    | nil => simp [MemL] at hW
    | cons J Js =>
      obtain ⟨hw, hws⟩ := hW
      simp only [ivCompOK, Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨?_, compOK_mem hS hm ws Js (pref + m + w) _ (add_mem (add_mem hpref hm) hw) hws h.2⟩
      have h0 : ((SI.hi : ℚ) : ℝ) ≤ ((prefI.lo : ℚ) : ℝ) := by exact_mod_cast h.1
      linarith [hS.2, hpref.1]

def ivRegime (m : IV) (P Wl Wa : List IV) : Bool :=
  match P, Wl with
  | _ :: _ :: _, w0 :: wt =>
      ivAllNonneg m P && decide (0 ≤ (m.add w0).lo) && ivCompOK (ivSol m P Wa) ((m.scale 2).add w0) m wt
  | _, _ => false

lemma regime_mem {m : ℝ} {mI : IV} (hm : IV.Mem m mI) (P Wl Wa : List ℝ) (PI WI AI : List IV)
    (hP : MemL P PI) (hW : MemL Wl WI) (hA : MemL Wa AI) (h : ivRegime mI PI WI AI = true) :
    CostRegime m P Wl Wa := by
  cases PI with
  | nil => simp [ivRegime] at h
  | cons I Is =>
    cases Is with
    | nil => simp [ivRegime] at h
    | cons J Js =>
      cases WI with
      | nil => simp [ivRegime] at h
      | cons K Ks =>
        cases P with
        | nil => simp [MemL] at hP
        | cons p Pt =>
          cases Pt with
          | nil => simp [MemL] at hP
          | cons q Qt =>
            cases Wl with
            | nil => simp [MemL] at hW
            | cons w Wt =>
              obtain ⟨hw, hWt⟩ := hW
              simp only [ivRegime, Bool.and_eq_true, decide_eq_true_eq] at h
              obtain ⟨⟨h1, h2⟩, h3⟩ := h
              refine ⟨allNonneg_mem hm _ (I :: J :: Js) hP h1, ?_, ?_⟩
              · have := (add_mem hm hw).1
                have h0 : (0 : ℝ) ≤ (((mI.add K).lo : ℚ) : ℝ) := by exact_mod_cast h2
                linarith
              · have hm2 : IV.Mem (2 * m) (IV.scale 2 mI) := scale_mem' 2 2 (by norm_num) hm
                exact compOK_mem (solPerRep_mem hm hP hA) hm Wt Ks (2 * m + w) _ (add_mem hm2 hw) hWt h3

/-! Chain -/

def ivChainOK : List (ℚ × ℚ) → List ℚ → IV → Bool
  | _, [], s => decide (s.hi ≤ 1)
  | [], _ :: _, _ => false
  | (a, b) :: hs, t :: ts, s =>
      decide (0 < a ∧ 0 < b ∧ a * a ≤ s.lo ∧ s.hi ≤ b * b ∧ 0 < t) &&
      decide (0 < s.lo + 1 - 2 * b * t) &&
      ivChainOK hs ts ⟨s.lo + 1 - 2 * b * t, s.hi + 1 - 2 * a * t⟩

lemma chain_mem : ∀ (ts : List ℚ) (hs : List (ℚ × ℚ)) (s : IV) (s2 : ℝ), IV.Mem s2 s →
    ivChainOK hs ts s = true → ChainPos (qcast ts) s2 ∧ chainEnd (qcast ts) s2 ≤ 1
  | [], hs, s, s2, hs2, h => by
    simp only [ivChainOK, decide_eq_true_eq] at h
    refine ⟨trivial, ?_⟩
    have h0 : ((s.hi : ℚ) : ℝ) ≤ 1 := by exact_mod_cast h
    simp only [qcast, chainEnd]
    linarith [hs2.2]
  | t :: ts, [], s, s2, hs2, h => by simp [ivChainOK] at h
  | t :: ts, (a, b) :: hs, s, s2, hs2, h => by
    simp only [ivChainOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨ha, hb, hab, hbb, ht⟩, hpos⟩, hrest⟩ := h
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    have ht' : (0 : ℝ) < t := by exact_mod_cast ht
    have hab' : (a : ℝ) * a ≤ s2 := by
      have : ((a * a : ℚ) : ℝ) ≤ (s.lo : ℝ) := by exact_mod_cast hab
      push_cast at this; linarith [hs2.1]
    have hbb' : s2 ≤ (b : ℝ) * b := by
      have : (s.hi : ℝ) ≤ ((b * b : ℚ) : ℝ) := by exact_mod_cast hbb
      push_cast at this; linarith [hs2.2]
    have hsq1 : (a : ℝ) ≤ Real.sqrt s2 := Real.le_sqrt_of_sq_le (by nlinarith)
    have hb0 : (0 : ℝ) ≤ b := by exact_mod_cast hb.le
    have hsq2 : Real.sqrt s2 ≤ b := Real.sqrt_le_iff.mpr ⟨hb0, by nlinarith⟩
    have hnew : IV.Mem (chainStep t s2) ⟨s.lo + 1 - 2 * b * t, s.hi + 1 - 2 * a * t⟩ := by
      unfold chainStep IV.Mem
      push_cast
      constructor <;> nlinarith [hs2.1, hs2.2]
    have hp : (0 : ℝ) < chainStep t s2 := by
      have h0 : (0 : ℝ) < (((s.lo + 1 - 2 * b * t : ℚ)) : ℝ) := by exact_mod_cast hpos
      exact lt_of_lt_of_le h0 hnew.1
    have ih := chain_mem ts hs _ _ hnew hrest
    exact ⟨⟨hp, ih.1⟩, ih.2⟩


/-! Row checker -/

/-- Rational certificate check of a row: levels, chain (with square root enclosures `hints`), memory, regime,
and the upper bound of the time. -/
def rowCheck (M T : ℚ) (hints : List (ℚ × ℚ)) (ts cs : List ℚ) : Bool :=
  levelsCheckQ ts cs && ivChainOK hints ts (IV.const 1) && decide ((ivMem ts).hi ≤ M) &&
  ivRegime (ivMem ts) (ivCap cs) (ivWl ts cs) (ivWa ts cs) &&
  decide ((ivTimeCore (ivMem ts) (ivCap cs) (ivWl ts cs) (ivWa ts cs)).hi ≤ T)

theorem rowCheck_sound (M T : ℚ) (hints : List (ℚ × ℚ)) (ts cs : List ℚ)
    (h : rowCheck M T hints ts cs = true) : RowCert (M : ℝ) (T : ℝ) (qcast ts) (qcast cs) := by
  simp only [rowCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hl, hc⟩, hm⟩, hr⟩, ht⟩ := h
  have hmem := memExp_mem ts cs hl
  have hcap := memL_cap ts cs hl
  have hwl := memL_wl ts cs hl
  have hwa := memL_wa ts cs hl
  refine ⟨levelsCheckQ_sound ts cs hl, ?_, ?_, regime_mem hmem _ _ _ _ _ _ hcap hwl hwa hr, ?_⟩
  · exact chain_mem ts hints (IV.const 1) 1 (by simp [IV.Mem, IV.const]) hc
  · have : ((ivMem ts).hi : ℝ) ≤ M := by exact_mod_cast hm
    exact hmem.2.trans this
  · have h1 := timeCore_mem hmem _ _ _ _ _ _ hcap hwl hwa
    have h2 : ((ivTimeCore (ivMem ts) (ivCap cs) (ivWl ts cs) (ivWa ts cs)).hi : ℝ) ≤ T := by exact_mod_cast ht
    exact h1.2.trans h2

/-- Rational check that the time bound is not much larger than the true time (lower enclosure). -/
def tightCheck (T eps : ℚ) (ts cs : List ℚ) : Bool :=
  levelsCheckQ ts cs &&
  decide (T - eps < (ivTimeCore (ivMem ts) (ivCap cs) (ivWl ts cs) (ivWa ts cs)).lo)

theorem tightCheck_sound (T eps : ℚ) (ts cs : List ℚ) (h : tightCheck T eps ts cs = true) :
    (T : ℝ) - eps < timeK (memExp (qcast ts)) (qcast ts) (qcast cs) := by
  simp only [tightCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hl, ht⟩ := h
  have hmem := memExp_mem ts cs hl
  have h1 := timeCore_mem hmem _ _ _ _ _ _ (memL_cap ts cs hl) (memL_wl ts cs hl) (memL_wa ts cs hl)
  have h2 : ((T - eps : ℚ) : ℝ) < (((ivTimeCore (ivMem ts) (ivCap cs) (ivWl ts cs) (ivWa ts cs)).lo : ℚ) : ℝ) := by
    exact_mod_cast ht
  push_cast at h2
  unfold timeK
  linarith [h1.1]


/-- Rational check that `lo < time <= hi` for a configuration (levels admissible). -/
def bandCheck (lo hi : ℚ) (ts cs : List ℚ) : Bool :=
  levelsCheckQ ts cs &&
  decide (lo < (ivTimeCore (ivMem ts) (ivCap cs) (ivWl ts cs) (ivWa ts cs)).lo) &&
  decide ((ivTimeCore (ivMem ts) (ivCap cs) (ivWl ts cs) (ivWa ts cs)).hi ≤ hi)

theorem bandCheck_sound (lo hi : ℚ) (ts cs : List ℚ) (h : bandCheck lo hi ts cs = true) :
    (lo : ℝ) < timeK (memExp (qcast ts)) (qcast ts) (qcast cs) ∧
      timeK (memExp (qcast ts)) (qcast ts) (qcast cs) ≤ hi := by
  simp only [bandCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hl, h1⟩, h2⟩ := h
  have hmem := memExp_mem ts cs hl
  have hc := timeCore_mem hmem _ _ _ _ _ _ (memL_cap ts cs hl) (memL_wl ts cs hl) (memL_wa ts cs hl)
  have e1 : (lo : ℝ) < (((ivTimeCore (ivMem ts) (ivCap cs) (ivWl ts cs) (ivWa ts cs)).lo : ℚ) : ℝ) := by
    exact_mod_cast h1
  have e2 : ((ivTimeCore (ivMem ts) (ivCap cs) (ivWl ts cs) (ivWa ts cs)).hi : ℝ) ≤ hi := by
    exact_mod_cast h2
  unfold timeK
  exact ⟨lt_of_lt_of_le e1 hc.1, hc.2.trans e2⟩


set_option maxRecDepth 100000

theorem row1_check : rowCheck (13 / 80 : ℚ) (298237 / 1000000 : ℚ)
    [((99999999999999 / 100000000000000 : ℚ), (50000000000001 / 50000000000000 : ℚ)), ((57440199338093 / 50000000000000 : ℚ), (11488039867619 / 10000000000000 : ℚ)), ((116915901533557 / 100000000000000 : ℚ), (58457950766781 / 50000000000000 : ℚ)), ((118204552125781 / 100000000000000 : ℚ), (29551138031447 / 25000000000000 : ℚ)), ((14878897143679 / 12500000000000 : ℚ), (59515588574721 / 50000000000000 : ℚ))]
    [(3401247 / 10000000 : ℚ), (4146999 / 10000000 : ℚ), (4147003 / 10000000 : ℚ), (1036751 / 2500000 : ℚ), (5951559 / 10000000 : ℚ)]
    [(74263 / 1000000 : ℚ), (282563 / 1000000 : ℚ), (282563 / 1000000 : ℚ), (282563 / 1000000 : ℚ), (282563 / 1000000 : ℚ)] = true := by decide +kernel

/-- Table row 1 (memory exponent at most 0.1625, `k = 6`, listed time 0.298236): the configuration
with chain cosines `ts` and bucket cosines `cs` is admissible, its chain closes, its memory exponent is at most
`M`, the cost formula is in its regime, and the time exponent is at most the listed time plus `10^-6`. -/
theorem row1 : RowCert (1625/10000:ℝ) (298237/1000000:ℝ)
    [(3401247:ℝ)/10000000, (4146999:ℝ)/10000000, (4147003:ℝ)/10000000, (4147004:ℝ)/10000000, (5951559:ℝ)/10000000]
    [(74263:ℝ)/1000000, (282563:ℝ)/1000000, (282563:ℝ)/1000000, (282563:ℝ)/1000000, (282563:ℝ)/1000000] := by
  have h := rowCheck_sound _ _ _ _ _ row1_check
  convert h using 1 <;> norm_num [qcast]


lemma row1_tight_check : tightCheck (298237 / 1000000 : ℚ) (1 / 100000 : ℚ)
    [(3401247 / 10000000 : ℚ), (4146999 / 10000000 : ℚ), (4147003 / 10000000 : ℚ), (1036751 / 2500000 : ℚ), (5951559 / 10000000 : ℚ)]
    [(74263 / 1000000 : ℚ), (282563 / 1000000 : ℚ), (282563 / 1000000 : ℚ), (282563 / 1000000 : ℚ), (282563 / 1000000 : ℚ)] = true := by decide +kernel

/-- The time bound of row 1 is sharp up to `10^-5`: the same configuration does not satisfy the bound
lowered by `10^-5`. -/
theorem row1_content :
    ¬ timeK (memExp [(3401247:ℝ)/10000000, (4146999:ℝ)/10000000, (4147003:ℝ)/10000000, (4147004:ℝ)/10000000, (5951559:ℝ)/10000000]) [(3401247:ℝ)/10000000, (4146999:ℝ)/10000000, (4147003:ℝ)/10000000, (4147004:ℝ)/10000000, (5951559:ℝ)/10000000]
        [(74263:ℝ)/1000000, (282563:ℝ)/1000000, (282563:ℝ)/1000000, (282563:ℝ)/1000000, (282563:ℝ)/1000000] ≤ (298237/1000000:ℝ) - 1 / 100000 := by
  have h := tightCheck_sound _ _ _ _ row1_tight_check
  intro hle
  have h' : ((298237/1000000:ℝ)) - 1 / 100000 < timeK (memExp (qcast [(3401247 / 10000000 : ℚ), (4146999 / 10000000 : ℚ), (4147003 / 10000000 : ℚ), (1036751 / 2500000 : ℚ), (5951559 / 10000000 : ℚ)])) (qcast [(3401247 / 10000000 : ℚ), (4146999 / 10000000 : ℚ), (4147003 / 10000000 : ℚ), (1036751 / 2500000 : ℚ), (5951559 / 10000000 : ℚ)]) (qcast [(74263 / 1000000 : ℚ), (282563 / 1000000 : ℚ), (282563 / 1000000 : ℚ), (282563 / 1000000 : ℚ), (282563 / 1000000 : ℚ)]) := by
    convert h using 1 <;> norm_num
  have e1 : qcast [(3401247 / 10000000 : ℚ), (4146999 / 10000000 : ℚ), (4147003 / 10000000 : ℚ), (1036751 / 2500000 : ℚ), (5951559 / 10000000 : ℚ)] = [(3401247:ℝ)/10000000, (4146999:ℝ)/10000000, (4147003:ℝ)/10000000, (4147004:ℝ)/10000000, (5951559:ℝ)/10000000] := by norm_num [qcast]
  have e2 : qcast [(74263 / 1000000 : ℚ), (282563 / 1000000 : ℚ), (282563 / 1000000 : ℚ), (282563 / 1000000 : ℚ), (282563 / 1000000 : ℚ)] = [(74263:ℝ)/1000000, (282563:ℝ)/1000000, (282563:ℝ)/1000000, (282563:ℝ)/1000000, (282563:ℝ)/1000000] := by norm_num [qcast]
  rw [e1, e2] at h'
  linarith

theorem row2_check : rowCheck (33 / 200 : ℚ) (74199 / 250000 : ℚ)
    [((99999999999999 / 100000000000000 : ℚ), (50000000000001 / 50000000000000 : ℚ)), ((56334660733867 / 50000000000000 : ℚ), (56334660733869 / 50000000000000 : ℚ)), ((11535867727289 / 10000000000000 : ℚ), (23071735454579 / 20000000000000 : ℚ)), ((29258351868413 / 25000000000000 : ℚ), (117033407473659 / 100000000000000 : ℚ)), ((29523783846041 / 25000000000000 : ℚ), (118095135384173 / 100000000000000 : ℚ))]
    [(913203 / 2500000 : ℚ), (208281 / 500000 : ℚ), (4165619 / 10000000 : ℚ), (416563 / 1000000 : ℚ), (5904757 / 10000000 : ℚ)]
    [(147121 / 1000000 : ℚ), (288649 / 1000000 : ℚ), (288649 / 1000000 : ℚ), (288649 / 1000000 : ℚ), (288649 / 1000000 : ℚ)] = true := by decide +kernel

/-- Table row 2 (memory exponent at most 0.165, `k = 6`, listed time 0.296795): the configuration
with chain cosines `ts` and bucket cosines `cs` is admissible, its chain closes, its memory exponent is at most
`M`, the cost formula is in its regime, and the time exponent is at most the listed time plus `10^-6`. -/
theorem row2 : RowCert (1650/10000:ℝ) (296796/1000000:ℝ)
    [(3652812:ℝ)/10000000, (4165620:ℝ)/10000000, (4165619:ℝ)/10000000, (4165630:ℝ)/10000000, (5904757:ℝ)/10000000]
    [(147121:ℝ)/1000000, (288649:ℝ)/1000000, (288649:ℝ)/1000000, (288649:ℝ)/1000000, (288649:ℝ)/1000000] := by
  have h := rowCheck_sound _ _ _ _ _ row2_check
  convert h using 1 <;> norm_num [qcast]


lemma row2_tight_check : tightCheck (74199 / 250000 : ℚ) (1 / 100000 : ℚ)
    [(913203 / 2500000 : ℚ), (208281 / 500000 : ℚ), (4165619 / 10000000 : ℚ), (416563 / 1000000 : ℚ), (5904757 / 10000000 : ℚ)]
    [(147121 / 1000000 : ℚ), (288649 / 1000000 : ℚ), (288649 / 1000000 : ℚ), (288649 / 1000000 : ℚ), (288649 / 1000000 : ℚ)] = true := by decide +kernel

/-- The time bound of row 2 is sharp up to `10^-5`: the same configuration does not satisfy the bound
lowered by `10^-5`. -/
theorem row2_content :
    ¬ timeK (memExp [(3652812:ℝ)/10000000, (4165620:ℝ)/10000000, (4165619:ℝ)/10000000, (4165630:ℝ)/10000000, (5904757:ℝ)/10000000]) [(3652812:ℝ)/10000000, (4165620:ℝ)/10000000, (4165619:ℝ)/10000000, (4165630:ℝ)/10000000, (5904757:ℝ)/10000000]
        [(147121:ℝ)/1000000, (288649:ℝ)/1000000, (288649:ℝ)/1000000, (288649:ℝ)/1000000, (288649:ℝ)/1000000] ≤ (296796/1000000:ℝ) - 1 / 100000 := by
  have h := tightCheck_sound _ _ _ _ row2_tight_check
  intro hle
  have h' : ((296796/1000000:ℝ)) - 1 / 100000 < timeK (memExp (qcast [(913203 / 2500000 : ℚ), (208281 / 500000 : ℚ), (4165619 / 10000000 : ℚ), (416563 / 1000000 : ℚ), (5904757 / 10000000 : ℚ)])) (qcast [(913203 / 2500000 : ℚ), (208281 / 500000 : ℚ), (4165619 / 10000000 : ℚ), (416563 / 1000000 : ℚ), (5904757 / 10000000 : ℚ)]) (qcast [(147121 / 1000000 : ℚ), (288649 / 1000000 : ℚ), (288649 / 1000000 : ℚ), (288649 / 1000000 : ℚ), (288649 / 1000000 : ℚ)]) := by
    convert h using 1 <;> norm_num
  have e1 : qcast [(913203 / 2500000 : ℚ), (208281 / 500000 : ℚ), (4165619 / 10000000 : ℚ), (416563 / 1000000 : ℚ), (5904757 / 10000000 : ℚ)] = [(3652812:ℝ)/10000000, (4165620:ℝ)/10000000, (4165619:ℝ)/10000000, (4165630:ℝ)/10000000, (5904757:ℝ)/10000000] := by norm_num [qcast]
  have e2 : qcast [(147121 / 1000000 : ℚ), (288649 / 1000000 : ℚ), (288649 / 1000000 : ℚ), (288649 / 1000000 : ℚ), (288649 / 1000000 : ℚ)] = [(147121:ℝ)/1000000, (288649:ℝ)/1000000, (288649:ℝ)/1000000, (288649:ℝ)/1000000, (288649:ℝ)/1000000] := by norm_num [qcast]
  rw [e1, e2] at h'
  linarith

theorem row3_check : rowCheck (67 / 400 : ℚ) (295681 / 1000000 : ℚ)
    [((99999999999999 / 100000000000000 : ℚ), (50000000000001 / 50000000000000 : ℚ)), ((55327023234581 / 50000000000000 : ℚ), (55327023234583 / 50000000000000 : ℚ)), ((14246622327339 / 12500000000000 : ℚ), (56986489309359 / 50000000000000 : ℚ)), ((14500962947589 / 12500000000000 : ℚ), (1450096294759 / 1250000000000 : ℚ)), ((58642048834819 / 50000000000000 : ℚ), (117284097669649 / 100000000000000 : ℚ))]
    [(3877841 / 10000000 : ℚ), (4181717 / 10000000 : ℚ), (1045429 / 2500000 : ℚ), (4181717 / 10000000 : ℚ), (1172841 / 2000000 : ℚ)]
    [(55657 / 250000 : ℚ), (147667 / 500000 : ℚ), (147667 / 500000 : ℚ), (147667 / 500000 : ℚ), (147667 / 500000 : ℚ)] = true := by decide +kernel

/-- Table row 3 (memory exponent at most 0.1675, `k = 6`, listed time 0.295680): the configuration
with chain cosines `ts` and bucket cosines `cs` is admissible, its chain closes, its memory exponent is at most
`M`, the cost formula is in its regime, and the time exponent is at most the listed time plus `10^-6`. -/
theorem row3 : RowCert (1675/10000:ℝ) (295681/1000000:ℝ)
    [(3877841:ℝ)/10000000, (4181717:ℝ)/10000000, (4181716:ℝ)/10000000, (4181717:ℝ)/10000000, (5864205:ℝ)/10000000]
    [(222628:ℝ)/1000000, (295334:ℝ)/1000000, (295334:ℝ)/1000000, (295334:ℝ)/1000000, (295334:ℝ)/1000000] := by
  have h := rowCheck_sound _ _ _ _ _ row3_check
  convert h using 1 <;> norm_num [qcast]


lemma row3_tight_check : tightCheck (295681 / 1000000 : ℚ) (1 / 100000 : ℚ)
    [(3877841 / 10000000 : ℚ), (4181717 / 10000000 : ℚ), (1045429 / 2500000 : ℚ), (4181717 / 10000000 : ℚ), (1172841 / 2000000 : ℚ)]
    [(55657 / 250000 : ℚ), (147667 / 500000 : ℚ), (147667 / 500000 : ℚ), (147667 / 500000 : ℚ), (147667 / 500000 : ℚ)] = true := by decide +kernel

/-- The time bound of row 3 is sharp up to `10^-5`: the same configuration does not satisfy the bound
lowered by `10^-5`. -/
theorem row3_content :
    ¬ timeK (memExp [(3877841:ℝ)/10000000, (4181717:ℝ)/10000000, (4181716:ℝ)/10000000, (4181717:ℝ)/10000000, (5864205:ℝ)/10000000]) [(3877841:ℝ)/10000000, (4181717:ℝ)/10000000, (4181716:ℝ)/10000000, (4181717:ℝ)/10000000, (5864205:ℝ)/10000000]
        [(222628:ℝ)/1000000, (295334:ℝ)/1000000, (295334:ℝ)/1000000, (295334:ℝ)/1000000, (295334:ℝ)/1000000] ≤ (295681/1000000:ℝ) - 1 / 100000 := by
  have h := tightCheck_sound _ _ _ _ row3_tight_check
  intro hle
  have h' : ((295681/1000000:ℝ)) - 1 / 100000 < timeK (memExp (qcast [(3877841 / 10000000 : ℚ), (4181717 / 10000000 : ℚ), (1045429 / 2500000 : ℚ), (4181717 / 10000000 : ℚ), (1172841 / 2000000 : ℚ)])) (qcast [(3877841 / 10000000 : ℚ), (4181717 / 10000000 : ℚ), (1045429 / 2500000 : ℚ), (4181717 / 10000000 : ℚ), (1172841 / 2000000 : ℚ)]) (qcast [(55657 / 250000 : ℚ), (147667 / 500000 : ℚ), (147667 / 500000 : ℚ), (147667 / 500000 : ℚ), (147667 / 500000 : ℚ)]) := by
    convert h using 1 <;> norm_num
  have e1 : qcast [(3877841 / 10000000 : ℚ), (4181717 / 10000000 : ℚ), (1045429 / 2500000 : ℚ), (4181717 / 10000000 : ℚ), (1172841 / 2000000 : ℚ)] = [(3877841:ℝ)/10000000, (4181717:ℝ)/10000000, (4181716:ℝ)/10000000, (4181717:ℝ)/10000000, (5864205:ℝ)/10000000] := by norm_num [qcast]
  have e2 : qcast [(55657 / 250000 : ℚ), (147667 / 500000 : ℚ), (147667 / 500000 : ℚ), (147667 / 500000 : ℚ), (147667 / 500000 : ℚ)] = [(222628:ℝ)/1000000, (295334:ℝ)/1000000, (295334:ℝ)/1000000, (295334:ℝ)/1000000, (295334:ℝ)/1000000] := by norm_num [qcast]
  rw [e1, e2] at h'
  linarith

theorem row4_check : rowCheck (17 / 100 : ℚ) (294307 / 1000000 : ℚ)
    [((99999999999999 / 100000000000000 : ℚ), (50000000000001 / 50000000000000 : ℚ)), ((111958858515079 / 100000000000000 : ℚ), (111958858515083 / 100000000000000 : ℚ)), ((1158505141741 / 1000000000000 : ℚ), (23170102834821 / 20000000000000 : ℚ)), ((1848183400443 / 1562500000000 : ℚ), (118283737628359 / 100000000000000 : ℚ))]
    [(3732607 / 10000000 : ℚ), (4069997 / 10000000 : ℚ), (4070029 / 10000000 : ℚ), (5914187 / 10000000 : ℚ)]
    [(247751 / 1000000 : ℚ), (83631 / 250000 : ℚ), (83631 / 250000 : ℚ), (83631 / 250000 : ℚ)] = true := by decide +kernel

/-- Table row 4 (memory exponent at most 0.17, `k = 5`, listed time 0.294306): the configuration
with chain cosines `ts` and bucket cosines `cs` is admissible, its chain closes, its memory exponent is at most
`M`, the cost formula is in its regime, and the time exponent is at most the listed time plus `10^-6`. -/
theorem row4 : RowCert (1700/10000:ℝ) (294307/1000000:ℝ)
    [(3732607:ℝ)/10000000, (4069997:ℝ)/10000000, (4070029:ℝ)/10000000, (5914187:ℝ)/10000000]
    [(247751:ℝ)/1000000, (334524:ℝ)/1000000, (334524:ℝ)/1000000, (334524:ℝ)/1000000] := by
  have h := rowCheck_sound _ _ _ _ _ row4_check
  convert h using 1 <;> norm_num [qcast]


lemma row4_tight_check : tightCheck (294307 / 1000000 : ℚ) (1 / 100000 : ℚ)
    [(3732607 / 10000000 : ℚ), (4069997 / 10000000 : ℚ), (4070029 / 10000000 : ℚ), (5914187 / 10000000 : ℚ)]
    [(247751 / 1000000 : ℚ), (83631 / 250000 : ℚ), (83631 / 250000 : ℚ), (83631 / 250000 : ℚ)] = true := by decide +kernel

/-- The time bound of row 4 is sharp up to `10^-5`: the same configuration does not satisfy the bound
lowered by `10^-5`. -/
theorem row4_content :
    ¬ timeK (memExp [(3732607:ℝ)/10000000, (4069997:ℝ)/10000000, (4070029:ℝ)/10000000, (5914187:ℝ)/10000000]) [(3732607:ℝ)/10000000, (4069997:ℝ)/10000000, (4070029:ℝ)/10000000, (5914187:ℝ)/10000000]
        [(247751:ℝ)/1000000, (334524:ℝ)/1000000, (334524:ℝ)/1000000, (334524:ℝ)/1000000] ≤ (294307/1000000:ℝ) - 1 / 100000 := by
  have h := tightCheck_sound _ _ _ _ row4_tight_check
  intro hle
  have h' : ((294307/1000000:ℝ)) - 1 / 100000 < timeK (memExp (qcast [(3732607 / 10000000 : ℚ), (4069997 / 10000000 : ℚ), (4070029 / 10000000 : ℚ), (5914187 / 10000000 : ℚ)])) (qcast [(3732607 / 10000000 : ℚ), (4069997 / 10000000 : ℚ), (4070029 / 10000000 : ℚ), (5914187 / 10000000 : ℚ)]) (qcast [(247751 / 1000000 : ℚ), (83631 / 250000 : ℚ), (83631 / 250000 : ℚ), (83631 / 250000 : ℚ)]) := by
    convert h using 1 <;> norm_num
  have e1 : qcast [(3732607 / 10000000 : ℚ), (4069997 / 10000000 : ℚ), (4070029 / 10000000 : ℚ), (5914187 / 10000000 : ℚ)] = [(3732607:ℝ)/10000000, (4069997:ℝ)/10000000, (4070029:ℝ)/10000000, (5914187:ℝ)/10000000] := by norm_num [qcast]
  have e2 : qcast [(247751 / 1000000 : ℚ), (83631 / 250000 : ℚ), (83631 / 250000 : ℚ), (83631 / 250000 : ℚ)] = [(247751:ℝ)/1000000, (334524:ℝ)/1000000, (334524:ℝ)/1000000, (334524:ℝ)/1000000] := by norm_num [qcast]
  rw [e1, e2] at h'
  linarith

theorem row5_check : rowCheck (69 / 400 : ℚ) (292927 / 1000000 : ℚ)
    [((99999999999999 / 100000000000000 : ℚ), (50000000000001 / 50000000000000 : ℚ)), ((110451382970063 / 100000000000000 : ℚ), (110451382970067 / 100000000000000 : ℚ)), ((22843914114371 / 20000000000000 : ℚ), (114219570571861 / 100000000000000 : ℚ)), ((29133773764181 / 25000000000000 : ℚ), (29133773764183 / 25000000000000 : ℚ))]
    [(1950123 / 5000000 : ℚ), (258977 / 625000 : ℚ), (2071817 / 5000000 : ℚ), (1165351 / 2000000 : ℚ)]
    [(131953 / 500000 : ℚ), (10211 / 31250 : ℚ), (10211 / 31250 : ℚ), (10211 / 31250 : ℚ)] = true := by decide +kernel

/-- Table row 5 (memory exponent at most 0.1725, `k = 5`, listed time 0.292926): the configuration
with chain cosines `ts` and bucket cosines `cs` is admissible, its chain closes, its memory exponent is at most
`M`, the cost formula is in its regime, and the time exponent is at most the listed time plus `10^-6`. -/
theorem row5 : RowCert (1725/10000:ℝ) (292927/1000000:ℝ)
    [(3900246:ℝ)/10000000, (4143632:ℝ)/10000000, (4143634:ℝ)/10000000, (5826755:ℝ)/10000000]
    [(263906:ℝ)/1000000, (326752:ℝ)/1000000, (326752:ℝ)/1000000, (326752:ℝ)/1000000] := by
  have h := rowCheck_sound _ _ _ _ _ row5_check
  convert h using 1 <;> norm_num [qcast]


lemma row5_tight_check : tightCheck (292927 / 1000000 : ℚ) (1 / 100000 : ℚ)
    [(1950123 / 5000000 : ℚ), (258977 / 625000 : ℚ), (2071817 / 5000000 : ℚ), (1165351 / 2000000 : ℚ)]
    [(131953 / 500000 : ℚ), (10211 / 31250 : ℚ), (10211 / 31250 : ℚ), (10211 / 31250 : ℚ)] = true := by decide +kernel

/-- The time bound of row 5 is sharp up to `10^-5`: the same configuration does not satisfy the bound
lowered by `10^-5`. -/
theorem row5_content :
    ¬ timeK (memExp [(3900246:ℝ)/10000000, (4143632:ℝ)/10000000, (4143634:ℝ)/10000000, (5826755:ℝ)/10000000]) [(3900246:ℝ)/10000000, (4143632:ℝ)/10000000, (4143634:ℝ)/10000000, (5826755:ℝ)/10000000]
        [(263906:ℝ)/1000000, (326752:ℝ)/1000000, (326752:ℝ)/1000000, (326752:ℝ)/1000000] ≤ (292927/1000000:ℝ) - 1 / 100000 := by
  have h := tightCheck_sound _ _ _ _ row5_tight_check
  intro hle
  have h' : ((292927/1000000:ℝ)) - 1 / 100000 < timeK (memExp (qcast [(1950123 / 5000000 : ℚ), (258977 / 625000 : ℚ), (2071817 / 5000000 : ℚ), (1165351 / 2000000 : ℚ)])) (qcast [(1950123 / 5000000 : ℚ), (258977 / 625000 : ℚ), (2071817 / 5000000 : ℚ), (1165351 / 2000000 : ℚ)]) (qcast [(131953 / 500000 : ℚ), (10211 / 31250 : ℚ), (10211 / 31250 : ℚ), (10211 / 31250 : ℚ)]) := by
    convert h using 1 <;> norm_num
  have e1 : qcast [(1950123 / 5000000 : ℚ), (258977 / 625000 : ℚ), (2071817 / 5000000 : ℚ), (1165351 / 2000000 : ℚ)] = [(3900246:ℝ)/10000000, (4143632:ℝ)/10000000, (4143634:ℝ)/10000000, (5826755:ℝ)/10000000] := by norm_num [qcast]
  have e2 : qcast [(131953 / 500000 : ℚ), (10211 / 31250 : ℚ), (10211 / 31250 : ℚ), (10211 / 31250 : ℚ)] = [(263906:ℝ)/1000000, (326752:ℝ)/1000000, (326752:ℝ)/1000000, (326752:ℝ)/1000000] := by norm_num [qcast]
  rw [e1, e2] at h'
  linarith

theorem row6_check : rowCheck (7 / 40 : ℚ) (58421 / 200000 : ℚ)
    [((99999999999999 / 100000000000000 : ℚ), (50000000000001 / 50000000000000 : ℚ)), ((109109028040761 / 100000000000000 : ℚ), (21821805608153 / 20000000000000 : ℚ)), ((7048454634829 / 6250000000000 : ℚ), (112775274157269 / 100000000000000 : ℚ)), ((4599659900527 / 4000000000000 : ℚ), (57495748756591 / 50000000000000 : ℚ))]
    [(404761 / 1000000 : ℚ), (1052447 / 2500000 : ℚ), (1052449 / 2500000 : ℚ), (229983 / 400000 : ℚ)]
    [(277713 / 1000000 : ℚ), (19987 / 62500 : ℚ), (19987 / 62500 : ℚ), (19987 / 62500 : ℚ)] = true := by decide +kernel

/-- Table row 6 (memory exponent at most 0.175, `k = 5`, listed time 0.292104): the configuration
with chain cosines `ts` and bucket cosines `cs` is admissible, its chain closes, its memory exponent is at most
`M`, the cost formula is in its regime, and the time exponent is at most the listed time plus `10^-6`. -/
theorem row6 : RowCert (1750/10000:ℝ) (292105/1000000:ℝ)
    [(4047610:ℝ)/10000000, (4209788:ℝ)/10000000, (4209796:ℝ)/10000000, (5749575:ℝ)/10000000]
    [(277713:ℝ)/1000000, (319792:ℝ)/1000000, (319792:ℝ)/1000000, (319792:ℝ)/1000000] := by
  have h := rowCheck_sound _ _ _ _ _ row6_check
  convert h using 1 <;> norm_num [qcast]


lemma row6_tight_check : tightCheck (58421 / 200000 : ℚ) (1 / 100000 : ℚ)
    [(404761 / 1000000 : ℚ), (1052447 / 2500000 : ℚ), (1052449 / 2500000 : ℚ), (229983 / 400000 : ℚ)]
    [(277713 / 1000000 : ℚ), (19987 / 62500 : ℚ), (19987 / 62500 : ℚ), (19987 / 62500 : ℚ)] = true := by decide +kernel

/-- The time bound of row 6 is sharp up to `10^-5`: the same configuration does not satisfy the bound
lowered by `10^-5`. -/
theorem row6_content :
    ¬ timeK (memExp [(4047610:ℝ)/10000000, (4209788:ℝ)/10000000, (4209796:ℝ)/10000000, (5749575:ℝ)/10000000]) [(4047610:ℝ)/10000000, (4209788:ℝ)/10000000, (4209796:ℝ)/10000000, (5749575:ℝ)/10000000]
        [(277713:ℝ)/1000000, (319792:ℝ)/1000000, (319792:ℝ)/1000000, (319792:ℝ)/1000000] ≤ (292105/1000000:ℝ) - 1 / 100000 := by
  have h := tightCheck_sound _ _ _ _ row6_tight_check
  intro hle
  have h' : ((292105/1000000:ℝ)) - 1 / 100000 < timeK (memExp (qcast [(404761 / 1000000 : ℚ), (1052447 / 2500000 : ℚ), (1052449 / 2500000 : ℚ), (229983 / 400000 : ℚ)])) (qcast [(404761 / 1000000 : ℚ), (1052447 / 2500000 : ℚ), (1052449 / 2500000 : ℚ), (229983 / 400000 : ℚ)]) (qcast [(277713 / 1000000 : ℚ), (19987 / 62500 : ℚ), (19987 / 62500 : ℚ), (19987 / 62500 : ℚ)]) := by
    convert h using 1 <;> norm_num
  have e1 : qcast [(404761 / 1000000 : ℚ), (1052447 / 2500000 : ℚ), (1052449 / 2500000 : ℚ), (229983 / 400000 : ℚ)] = [(4047610:ℝ)/10000000, (4209788:ℝ)/10000000, (4209796:ℝ)/10000000, (5749575:ℝ)/10000000] := by norm_num [qcast]
  have e2 : qcast [(277713 / 1000000 : ℚ), (19987 / 62500 : ℚ), (19987 / 62500 : ℚ), (19987 / 62500 : ℚ)] = [(277713:ℝ)/1000000, (319792:ℝ)/1000000, (319792:ℝ)/1000000, (319792:ℝ)/1000000] := by norm_num [qcast]
  rw [e1, e2] at h'
  linarith

theorem row7_check : rowCheck (71 / 400 : ℚ) (7239 / 25000 : ℚ)
    [((99999999999999 / 100000000000000 : ℚ), (50000000000001 / 50000000000000 : ℚ)), ((22449928284963 / 20000000000000 : ℚ), (112249641424819 / 100000000000000 : ℚ)), ((23278687517007 / 20000000000000 : ℚ), (116393437585041 / 100000000000000 : ℚ))]
    [(3700009 / 10000000 : ℚ), (4032329 / 10000000 : ℚ), (727459 / 1250000 : ℚ)]
    [(147247 / 500000 : ℚ), (367287 / 1000000 : ℚ), (367287 / 1000000 : ℚ)] = true := by decide +kernel

/-- Table row 7 (memory exponent at most 0.1775, `k = 4`, listed time 0.289559): the configuration
with chain cosines `ts` and bucket cosines `cs` is admissible, its chain closes, its memory exponent is at most
`M`, the cost formula is in its regime, and the time exponent is at most the listed time plus `10^-6`. -/
theorem row7 : RowCert (1775/10000:ℝ) (289560/1000000:ℝ)
    [(3700009:ℝ)/10000000, (4032329:ℝ)/10000000, (5819672:ℝ)/10000000]
    [(294494:ℝ)/1000000, (367287:ℝ)/1000000, (367287:ℝ)/1000000] := by
  have h := rowCheck_sound _ _ _ _ _ row7_check
  convert h using 1 <;> norm_num [qcast]


lemma row7_tight_check : tightCheck (7239 / 25000 : ℚ) (1 / 100000 : ℚ)
    [(3700009 / 10000000 : ℚ), (4032329 / 10000000 : ℚ), (727459 / 1250000 : ℚ)]
    [(147247 / 500000 : ℚ), (367287 / 1000000 : ℚ), (367287 / 1000000 : ℚ)] = true := by decide +kernel

/-- The time bound of row 7 is sharp up to `10^-5`: the same configuration does not satisfy the bound
lowered by `10^-5`. -/
theorem row7_content :
    ¬ timeK (memExp [(3700009:ℝ)/10000000, (4032329:ℝ)/10000000, (5819672:ℝ)/10000000]) [(3700009:ℝ)/10000000, (4032329:ℝ)/10000000, (5819672:ℝ)/10000000]
        [(294494:ℝ)/1000000, (367287:ℝ)/1000000, (367287:ℝ)/1000000] ≤ (289560/1000000:ℝ) - 1 / 100000 := by
  have h := tightCheck_sound _ _ _ _ row7_tight_check
  intro hle
  have h' : ((289560/1000000:ℝ)) - 1 / 100000 < timeK (memExp (qcast [(3700009 / 10000000 : ℚ), (4032329 / 10000000 : ℚ), (727459 / 1250000 : ℚ)])) (qcast [(3700009 / 10000000 : ℚ), (4032329 / 10000000 : ℚ), (727459 / 1250000 : ℚ)]) (qcast [(147247 / 500000 : ℚ), (367287 / 1000000 : ℚ), (367287 / 1000000 : ℚ)]) := by
    convert h using 1 <;> norm_num
  have e1 : qcast [(3700009 / 10000000 : ℚ), (4032329 / 10000000 : ℚ), (727459 / 1250000 : ℚ)] = [(3700009:ℝ)/10000000, (4032329:ℝ)/10000000, (5819672:ℝ)/10000000] := by norm_num [qcast]
  have e2 : qcast [(147247 / 500000 : ℚ), (367287 / 1000000 : ℚ), (367287 / 1000000 : ℚ)] = [(294494:ℝ)/1000000, (367287:ℝ)/1000000, (367287:ℝ)/1000000] := by norm_num [qcast]
  rw [e1, e2] at h'
  linarith


/-! ## Content: the formula gives the known value range for `k = 3`, and all rows beat the earlier bound -/

lemma k3_band_check : bandCheck (2806 / 10000 : ℚ) (2807 / 10000 : ℚ)
    [(378609 / 1000000 : ℚ), (557401 / 1000000 : ℚ)]
    [(3587 / 10000 : ℚ), (403315 / 1000000 : ℚ)] = true := by decide +kernel

/-- The cost formula at a rational `k = 3` configuration (the entry of the table at memory 0.19, `k = 3`)
gives a time exponent in `(0.2806, 0.2807]`, close to the value `0.2846` of the algorithm of [1] at its minimal
memory, so the formula is not trivially small. -/
theorem k3_instance :
    (2806 / 10000 : ℝ) < timeK (memExp [(378609 : ℝ) / 1000000, (557401 : ℝ) / 1000000])
        [(378609 : ℝ) / 1000000, (557401 : ℝ) / 1000000] [(3587 : ℝ) / 10000, (403315 : ℝ) / 1000000] ∧
      timeK (memExp [(378609 : ℝ) / 1000000, (557401 : ℝ) / 1000000])
        [(378609 : ℝ) / 1000000, (557401 : ℝ) / 1000000] [(3587 : ℝ) / 10000, (403315 : ℝ) / 1000000]
        ≤ 2807 / 10000 := by
  have h := bandCheck_sound _ _ _ _ k3_band_check
  have e1 : qcast [(378609 / 1000000 : ℚ), (557401 / 1000000 : ℚ)] =
      [(378609 : ℝ) / 1000000, (557401 : ℝ) / 1000000] := by norm_num [qcast]
  have e2 : qcast [(3587 / 10000 : ℚ), (403315 / 1000000 : ℚ)] =
      [(3587 : ℝ) / 10000, (403315 : ℝ) / 1000000] := by norm_num [qcast]
  rw [e1, e2] at h
  push_cast at h
  norm_num at h ⊢
  exact h

/-- Every listed time of rows 1 to 7 is below the earlier bound `0.2989` ([2, Table 2]). -/
theorem rows_below_prev : ∀ T ∈ [(298237 : ℝ) / 1000000, 296796 / 1000000, 295681 / 1000000, 294307 / 1000000,
    292927 / 1000000, 292105 / 1000000, 289560 / 1000000], T < 2989 / 10000 := by
  intro T hT
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

#print axioms row1
#print axioms row1_content
#print axioms row2
#print axioms row2_content
#print axioms row3
#print axioms row3_content
#print axioms row4
#print axioms row4_content
#print axioms row5
#print axioms row5_content
#print axioms row6
#print axioms row6_content
#print axioms row7
#print axioms row7_content
#print axioms k3_instance
#print axioms rows_below_prev

end TupC1
