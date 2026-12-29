import CutQuery.Upper

/-!
# Upper bound with answers modulo `K` (README Section 12, Proposition 11)

For `K ≥ 3` take `z = ⌈K/6⌉`. Two cut queries at `z` and `-z` between two Hadamard transforms give a measured
vertex set `Y` whose coordinates are independent: `Y_j = 0` surely if `j` is not a neighbour of `u`, and
`Y_j = 0` with probability at most `1/4` if it is. The union of `m = O(log n)` measured sets is therefore the
neighbourhood of `u` except with probability `n 4^{-m}`. The circuit is explicit; minimum finding with this
bounded-error degree evaluation is the cited primitive.

For `4 ∣ K` the circuit of Section 11 is run with all multipliers scaled by `K / 4`.
-/

open Finset QueryModel QueryModel.Prog
open scoped ENNReal Kronecker

namespace CutQuery

local notation "ω" => ZMod.stdAddChar

/-! ## The two-query circuit -/

/-- The register: the query set and the number of the query. -/
abbrev PSg (n : ℕ) := (Fin n → Bool) × Fin 2

noncomputable def hadP (n : ℕ) : Matrix.unitaryGroup (PSg n) ℂ :=
  ⟨had n ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ), Matrix.kronecker_mem_unitary had_mem (one_mem _)⟩

theorem hadP_apply {n : ℕ} (v : PSg n → ℂ) (Y : Fin n → Bool) (p : Fin 2) :
    ((hadP n : Matrix (PSg n) (PSg n) ℂ).mulVec v) (Y, p) = ∑ X, had n Y X * v (X, p) := by
  simp only [hadP, Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun X _ => ?_
  rw [sum_eq_single p]
  · simp [Matrix.kroneckerMap_apply]
  · intro p' _ h
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne h.symm]
  · simp

def nextP (n : ℕ) : Equiv.Perm (PSg n) := (Equiv.refl _).prodCongr (Equiv.swap 0 1)

/-- The number of the set `Y`. -/
noncomputable def enc {n : ℕ} (Y : Fin n → Bool) : ℤ := ((Fintype.equivFin (Fin n → Bool) Y).val : ℤ)

/-- The two-query circuit at the vertex `u` with multiplier `z`. -/
noncomputable def probeAlg {n : ℕ} (u : Fin n) (z : ℤ) : QAlg n 2 (PSg n) where
  x s := Function.update s.1 u (decide (s.2 = 0))
  z s := if s.2 = 0 then z else -z
  U := ![hadP n, permG (nextP n), hadP n]
  init := (fun _ => false, 0)
  out s := enc s.1

/-- The phase difference seen by the coordinate `j`. -/
def fco {n : ℕ} (K : ℕ) (A : Weights n) (u : Fin n) (z : ℤ) (j : Fin n) : ZMod K :=
  if nbr A u j = true then ((-2 * z : ℤ) : ZMod K) else 0

/-- The probability that one coordinate is measured as `b`. -/
noncomputable def coordP {K : ℕ} [NeZero K] (a : ZMod K) (b : Bool) : ℝ :=
  Complex.normSq (1 + sgn b * ω a) / 4

theorem coordP_nonneg {K : ℕ} [NeZero K] (a : ZMod K) (b : Bool) : 0 ≤ coordP a b :=
  div_nonneg (Complex.normSq_nonneg _) (by norm_num)

theorem coordP_sum {K : ℕ} [NeZero K] (a : ZMod K) : coordP a true + coordP a false = 1 := by
  have hn : Complex.normSq (ω a) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_char, one_pow]
  simp only [coordP, sgn, if_true, Bool.false_eq_true, if_false, one_mul, neg_mul]
  rw [← sub_eq_add_neg, Complex.normSq_sub, Complex.normSq_add, map_one, hn]
  ring

theorem coordP_zero_false {K : ℕ} [NeZero K] : coordP (0 : ZMod K) false = 1 := by
  simp only [coordP, sgn, Bool.false_eq_true, if_false, one_mul, AddChar.map_zero_eq_one]
  norm_num

section Circuit

variable {n K : ℕ} [NeZero K] (A : Weights n) (u : Fin n) (z : ℤ)

theorem probe_phase (hA : IsSimple A) (X : Fin n → Bool) :
    (probeAlg u z).phase K A (X, 0) * (probeAlg u z).phase K A (X, 1)
      = ω ((z * degree A u : ℤ) : ZMod K) * ∏ j, ω (if X j then fco K A u z j else 0) := by
  have hchar : ∀ (s : Finset (Fin n)) (f : Fin n → ZMod K), (ω (∑ i ∈ s, f i) : ℂ) = ∏ i ∈ s, (ω (f i) : ℂ) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]
  rw [(probeAlg u z).phase_eq_char, (probeAlg u z).phase_eq_char, ← AddChar.map_add_eq_mul, ← hchar,
    ← AddChar.map_add_eq_mul]
  congr 1
  have h1 : ∑ j, (if X j then fco K A u z j else 0)
      = ((-2 * z * ∑ j ∈ univ.erase u, wt A j u * bitZ (X j) : ℤ) : ZMod K) := by
    rw [mul_sum, Int.cast_sum]
    rw [← sum_erase univ (a := u) (by simp [fco, nbr])]
    refine sum_congr rfl fun j hj => ?_
    have hju : j ≠ u := (mem_erase.mp hj).1
    rcases wt_simple hA j u with h | h <;> cases hX : X j <;> simp [fco, nbr, hju, h, bitZ]
  rw [h1, ← Int.cast_add, ← Int.cast_add]
  congr 1
  have h2 := cut_diff A u X
  simp only [probeAlg, Fin.isValue, if_true, one_ne_zero, if_false, decide_true, decide_false]
  linear_combination z * h2

theorem probe_state0 (s : PSg n) (h : 0 ≤ 2) :
    (probeAlg u z).state K A 0 h s = if s.2 = 0 then kappa n 2 else 0 := by
  obtain ⟨X, p⟩ := s
  haveI : NeZero n := ⟨(Fin.pos u).ne'⟩
  change ((hadP n : Matrix (PSg n) (PSg n) ℂ).mulVec (Pi.single (fun _ => false, 0) 1)) (X, p) = _
  rw [hadP_apply]
  by_cases hp : p = 0
  · subst hp
    rw [sum_eq_single (fun _ => false)]
    · rw [Pi.single_eq_same, mul_one, had_zero, if_pos rfl]
    · intro Y _ hY
      rw [Pi.single_eq_of_ne (by simpa using hY), mul_zero]
    · simp
  · rw [if_neg hp]
    refine sum_eq_zero fun Y _ => ?_
    rw [Pi.single_eq_of_ne (by simp [hp]), mul_zero]

theorem probe_state1 (X : Fin n → Bool) (p : Fin 2) (h : 1 ≤ 2) :
    (probeAlg u z).state K A 1 h (X, p)
      = if p = 1 then (probeAlg u z).phase K A (X, 0) * kappa n 2 else 0 := by
  change ((permG (nextP n) : Matrix (PSg n) (PSg n) ℂ).mulVec
    fun s => (probeAlg u z).phase K A s * (probeAlg u z).state K A 0 (by omega) s) (X, p) = _
  rw [permG_apply, probe_state0]
  have e : nextP n (X, p) = (X, Equiv.swap 0 1 p) := rfl
  rw [e]
  fin_cases p <;> simp

theorem probe_state2 (hA : IsSimple A) (Y : Fin n → Bool) (p : Fin 2) (h : 2 ≤ 2) :
    (probeAlg u z).state K A 2 h (Y, p)
      = if p = 1 then ω ((z * degree A u : ℤ) : ZMod K) * (kappa n 2 * kappa n 2)
          * ∏ j, (1 + sgn (Y j) * ω (fco K A u z j)) else 0 := by
  change ((hadP n : Matrix (PSg n) (PSg n) ℂ).mulVec
    fun s => (probeAlg u z).phase K A s * (probeAlg u z).state K A 1 (by omega) s) (Y, p) = _
  rw [hadP_apply]
  simp_rw [probe_state1]
  by_cases hp : p = 1
  swap
  · simp [hp]
  subst hp
  simp only [if_true]
  have h1 : ∀ X, had n Y X * ((probeAlg u z).phase K A (X, 1) * ((probeAlg u z).phase K A (X, 0) * kappa n 2))
      = ω ((z * degree A u : ℤ) : ZMod K) * (kappa n 2 * kappa n 2)
        * ∏ j, (sgn (Y j && X j) * ω (if X j then fco K A u z j else 0)) := by
    intro X
    have h2 := probe_phase (K := K) A u z hA X
    rw [prod_mul_distrib]
    simp only [had, Matrix.of_apply]
    linear_combination (kappa n 2 * kappa n 2 * ∏ j, sgn (Y j && X j)) * h2
  simp_rw [h1]
  rw [← mul_sum]
  congr 1
  have h3 := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset Bool))
    (fun j b => sgn (Y j && b) * (ω (if b then fco K A u z j else 0) : ℂ))
  rw [Fintype.piFinset_univ] at h3
  rw [← h3]
  refine prod_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  simp [sgn, add_comm]

theorem probe_acc (hA : IsSimple A) (Y : Fin n → Bool) :
    (probeAlg u z).acc K A (enc Y) = ∏ j, coordP (fco K A u z j) (Y j) := by
  have henc : ∀ X : Fin n → Bool, enc X = enc Y ↔ X = Y := by
    intro X
    unfold enc
    rw [Nat.cast_inj, Fin.val_inj, Equiv.apply_eq_iff_eq]
  unfold QAlg.acc
  rw [Fintype.sum_prod_type, sum_eq_single Y]
  · rw [Fin.sum_univ_two]
    have e : ∀ p, (probeAlg u z).out (Y, p) = enc Y := fun _ => rfl
    simp only [e, if_true, probe_state2 A u z hA, zero_ne_one, if_false, map_zero, zero_add]
    have hk : Complex.normSq (kappa n 2 * kappa n 2) = ((4 : ℝ) ^ n)⁻¹ := by
      rw [kappa_mul_self, map_inv₀, map_pow]
      have : Complex.normSq ((2 : ℕ) : ℂ) = 4 := by
        rw [Complex.normSq_natCast]
        norm_num
      rw [this]
    have hw : Complex.normSq (ω ((z * degree A u : ℤ) : ZMod K)) = 1 := by
      rw [Complex.normSq_eq_norm_sq, norm_char, one_pow]
    have hc : ∏ j, coordP (fco K A u z j) (Y j)
        = (∏ j, Complex.normSq (1 + sgn (Y j) * ω (fco K A u z j))) / (4 : ℝ) ^ n := by
      simp only [coordP]
      rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
    rw [hc, map_mul, map_mul, hk, hw, map_prod]
    ring
  · intro X _ hX
    refine sum_eq_zero fun p _ => if_neg ?_
    exact fun h => hX ((henc X).mp h)
  · simp

end Circuit

/-- The multiplier used for the modulus `K`. -/
def zK (K : ℕ) : ℤ := ((K + 5) / 6 : ℕ)

theorem coordP_le {K : ℕ} [NeZero K] (hK : 3 ≤ K) : coordP (((-2 * zK K : ℤ)) : ZMod K) false ≤ 1 / 4 := by
  unfold coordP
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hπ := Real.pi_pos
  set m : ℕ := (K + 5) / 6 with hm
  have hm1 : K ≤ 6 * m := by omega
  have hm2 : 3 * m ≤ K := by omega
  set a : ℝ := 4 * Real.pi * m / K with ha
  have hchar : (ω (((-2 * zK K : ℤ)) : ZMod K) : ℂ) = Complex.exp (((-a : ℝ) : ℂ) * Complex.I) := by
    rw [ZMod.stdAddChar_coe]
    congr 1
    have : zK K = (m : ℤ) := rfl
    rw [this, ha]
    push_cast
    ring
  have hns : Complex.normSq (1 + Complex.exp (((-a : ℝ) : ℂ) * Complex.I)) = 2 + 2 * Real.cos a := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    have := Real.sin_sq_add_cos_sq a
    nlinarith
  have hcos : Real.cos a ≤ -(1 / 2) := by
    have h23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [e, Real.cos_pi_sub, Real.cos_pi_div_three]
    have hlo : 2 * Real.pi / 3 ≤ a := by
      rw [ha, div_le_div_iff₀ (by norm_num) hK0]
      have : (K : ℝ) ≤ 6 * m := by exact_mod_cast hm1
      nlinarith
    have hhi : a ≤ 4 * Real.pi / 3 := by
      rw [ha, div_le_div_iff₀ hK0 (by norm_num)]
      have : 3 * (m : ℝ) ≤ K := by exact_mod_cast hm2
      nlinarith
    rcases le_total a Real.pi with h | h
    · rw [← h23]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h hlo
    · have e : Real.cos a = Real.cos (2 * Real.pi - a) := (Real.cos_two_pi_sub a).symm
      rw [e, ← h23]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  have e : (1 : ℂ) + sgn false * ω (((-2 * zK K : ℤ)) : ZMod K)
      = 1 + Complex.exp (((-a : ℝ) : ℂ) * Complex.I) := by
    rw [hchar]
    simp [sgn]
  rw [e, hns]
  linarith

/-! ## The program -/

/-- The queries of the program. -/
inductive KQ (n : ℕ) : Type
  | find : KQ n
  | probe : Fin n → KQ n

/-- The answer types. -/
abbrev KR (n : ℕ) : KQ n → Type
  | .find => Fin n
  | .probe _ => Fin n → Bool

/-- The number of repetitions of the circuit. -/
def reps (n : ℕ) : ℕ := Nat.clog 2 n + 11

/-- Costs in cut queries: one circuit takes `2`, one oracle call of minimum finding computes and uncomputes
`reps n` circuits. -/
noncomputable def kqCost (n : ℕ) : KQ n → ℕ
  | .find => mfCalls n * (4 * reps n)
  | .probe _ => 2

/-- Run the circuit at `u` `m` times, take the union with `W`, continue with `K`. -/
def probeK {n : ℕ} {α : Type} (u : Fin n) : ℕ → (Fin n → Bool) → ((Fin n → Bool) → Prog (KQ n) (KR n) α) →
    Prog (KQ n) (KR n) α
  | 0, W, f => f W
  | m + 1, W, f => .query (.probe u) fun Y => probeK u m (fun j => W j || Y j) f

/-- The number of elements of a set. -/
def cntK {n : ℕ} (V : Fin n → Bool) : ℤ := ((univ.filter fun j => V j = true).card : ℤ)

/-- Rounds of find, read the degree, keep the smaller value. -/
def loopK (n : ℕ) : ℕ → ℤ → Prog (KQ n) (KR n) ℤ
  | 0, acc => .pure acc
  | r + 1, acc => .query .find fun u => probeK u (reps n) (fun _ => false) fun V => loopK n r (min acc (cntK V))

/-- The minimum degree program for answers modulo `K`. -/
def degKProg (n : ℕ) : Prog (KQ n) (KR n) ℤ := loopK n 4 n

/-- The law of the union of `W` and `m` measured sets. -/
noncomputable def lawN {n : ℕ} (ans : (q : KQ n) → PMF (KR n q)) (u : Fin n) : ℕ → (Fin n → Bool) →
    PMF (Fin n → Bool)
  | 0, W => PMF.pure W
  | m + 1, W => (ans (.probe u) : PMF (Fin n → Bool)).bind fun Y => lawN ans u m fun j => W j || Y j

/-- The answer law of `probe u` is the output law of the two-query circuit. -/
def ProbeSpec {n : ℕ} (K : ℕ) [NeZero K] (A : Weights n) (ans : (q : KQ n) → PMF (KR n q)) : Prop :=
  ∀ u (Y : Fin n → Bool), (ans (.probe u) : PMF (Fin n → Bool)) Y
    = ENNReal.ofReal ((probeAlg u (zK K)).acc K A (enc Y))

/-- Specification of minimum finding with a bounded-error evaluation: if the evaluation by `reps n` circuits
misses the degree with probability at most `η` at every vertex, then the returned vertex fails to have minimum
degree with probability at most `1/2 + 4 mfCalls(n) √η`. -/
def NoisyFindSpec {n : ℕ} [NeZero n] (A : Weights n) (ans : (q : KQ n) → PMF (KR n q)) : Prop :=
  ∀ η : ℝ, 0 ≤ η →
    (∀ u, (lawN ans u (reps n) fun _ => false).toOuterMeasure {V | cntK V ≠ degree A u} ≤ ENNReal.ofReal η) →
    (ans .find : PMF (Fin n)).toOuterMeasure {u | degree A u ≠ minDegree A}
      ≤ ENNReal.ofReal (1 / 2 + 4 * mfCalls n * Real.sqrt η)

theorem tsum_le_add_mass {α : Type*} (p : PMF α) (f : α → ℝ≥0∞) (c e : ℝ≥0∞) (B : Set α)
    (h : ∀ a, f a ≤ c + B.indicator (fun _ => e) a) : ∑' a, p a * f a ≤ c + e * p.toOuterMeasure B := by
  calc ∑' a, p a * f a ≤ ∑' a, (p a * c + e * B.indicator p a) := by
        refine ENNReal.tsum_le_tsum fun a => ?_
        refine (mul_le_mul' le_rfl (h a)).trans (le_of_eq ?_)
        by_cases ha : a ∈ B <;> simp [ha] <;> ring
    _ = c + e * p.toOuterMeasure B := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.tsum_mul_left,
          PMF.toOuterMeasure_apply]

section Program

variable {n : ℕ} (ans : (q : KQ n) → PMF (KR n q))

/-- The law of the output. -/
noncomputable def outLaw {α : Type} (p : Prog (KQ n) (KR n) α) : PMF α := (eval ans (kqCost n) p).map Prod.fst

theorem outLaw_pure {α : Type} (a : α) : outLaw ans (.pure a) = PMF.pure a := by
  simp [outLaw, eval, PMF.pure_map]

theorem outLaw_query {α : Type} (q : KQ n) (f : KR n q → Prog (KQ n) (KR n) α) :
    outLaw ans (.query q f) = (ans q).bind fun r => outLaw ans (f r) := by
  simp only [outLaw, eval, PMF.map_bind, PMF.map_comp]
  rfl

theorem outLaw_probeK {α : Type} (u : Fin n) (f : (Fin n → Bool) → Prog (KQ n) (KR n) α) :
    ∀ (m : ℕ) (W : Fin n → Bool), outLaw ans (probeK u m W f) = (lawN ans u m W).bind fun V => outLaw ans (f V) := by
  intro m
  induction m with
  | zero => intro W; simp [probeK, lawN, PMF.pure_bind]
  | succ m ih =>
    intro W
    simp only [probeK, lawN, outLaw_query, ih, PMF.bind_bind]

theorem lawN_false (u j : Fin n) : ∀ (m : ℕ) (W : Fin n → Bool),
    (lawN ans u m W).toOuterMeasure {V | V j = false}
      = if W j = true then 0 else
        ((ans (.probe u) : PMF (Fin n → Bool)).toOuterMeasure {Y | Y j = false}) ^ m := by
  intro m
  induction m with
  | zero =>
    intro W
    classical
    rw [lawN, PMF.toOuterMeasure_pure_apply]
    cases h : W j <;> simp [h]
  | succ m ih =>
    intro W
    classical
    rw [lawN, PMF.toOuterMeasure_bind_apply]
    simp_rw [ih]
    cases h : W j
    swap
    · simp
    simp only [Bool.false_or, Bool.false_eq_true, if_false]
    rw [pow_succ', PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun Y => ?_
    cases hY : Y j <;> simp [hY]

theorem probe_marginal (K : ℕ) [NeZero K] (A : Weights n) (hA : IsSimple A) (hp : ProbeSpec K A ans)
    (u j : Fin n) : (ans (.probe u) : PMF (Fin n → Bool)).toOuterMeasure {Y | Y j = false}
      = ENNReal.ofReal (coordP (fco K A u (zK K) j) false) := by
  classical
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  have h1 : ∀ Y : Fin n → Bool, Set.indicator {Y : Fin n → Bool | Y j = false}
        (ans (.probe u) : PMF (Fin n → Bool)) Y
      = ENNReal.ofReal (∏ i, if i = j ∧ Y i = true then 0 else coordP (fco K A u (zK K) i) (Y i)) := by
    intro Y
    cases hY : Y j
    · rw [Set.indicator_of_mem (by simpa using hY), hp, probe_acc A u _ hA]
      congr 1
      refine prod_congr rfl fun i _ => (if_neg ?_).symm
      rintro ⟨rfl, h⟩
      rw [hY] at h
      exact Bool.false_ne_true h
    · rw [Set.indicator_of_notMem (by simp [hY]), Finset.prod_eq_zero (i := j) (mem_univ j) (by simp [hY]),
        ENNReal.ofReal_zero]
  rw [sum_congr rfl fun Y _ => h1 Y, ← ENNReal.ofReal_sum_of_nonneg]
  swap
  · refine fun Y _ => prod_nonneg fun i _ => ?_
    split_ifs
    exacts [le_rfl, coordP_nonneg _ _]
  congr 1
  have h2 := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset Bool))
    (fun i b => if i = j ∧ b = true then 0 else coordP (fco K A u (zK K) i) b)
  rw [Fintype.piFinset_univ] at h2
  rw [← h2, prod_eq_single j]
  · simp [Fintype.sum_bool]
  · intro i _ hi
    simp [Fintype.sum_bool, hi, coordP_sum]
  · simp

/-- The degree read from `m` circuits is wrong with probability at most `n 4^{-m}`. -/
theorem read_fail (K : ℕ) [NeZero K] (hK : 3 ≤ K) (A : Weights n) (hA : IsSimple A) (hp : ProbeSpec K A ans)
    (u : Fin n) (m : ℕ) : (lawN ans u m fun _ => false).toOuterMeasure {V | cntK V ≠ degree A u}
      ≤ ENNReal.ofReal (n * (1 / 4) ^ m) := by
  classical
  set P := lawN ans u m fun _ => false with hP
  have hj : ∀ j, P.toOuterMeasure {V | V j ≠ nbr A u j} ≤ ENNReal.ofReal ((1 / 4) ^ m) := by
    intro j
    have h1 := lawN_false ans u j m (fun _ => false)
    rw [← hP, if_neg (by simp), probe_marginal ans K A hA hp] at h1
    cases hn : nbr A u j
    · have h2 : fco K A u (zK K) j = 0 := by simp [fco, hn]
      rw [h2, coordP_zero_false, ENNReal.ofReal_one, one_pow, PMF.toOuterMeasure_apply_eq_one_iff] at h1
      have h3 : P.toOuterMeasure {V | V j ≠ false} = 0 := by
        rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
        intro V hV hV'
        exact hV' (h1 hV)
      rw [h3]
      exact bot_le
    · have h2 : fco K A u (zK K) j = ((-2 * zK K : ℤ) : ZMod K) := by simp [fco, hn]
      have e : {V : Fin n → Bool | V j ≠ true} = {V | V j = false} := by
        ext V
        simp
      rw [e, h1, h2, ← ENNReal.ofReal_pow (coordP_nonneg _ _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (coordP_nonneg _ _) (coordP_le hK) m)
  have hsub : {V : Fin n → Bool | cntK V ≠ degree A u} ⊆ ⋃ j ∈ (univ : Finset (Fin n)), {V | V j ≠ nbr A u j} := by
    intro V hV
    by_contra hc
    simp only [mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_not] at hc
    apply hV
    have : V = nbr A u := funext hc
    rw [this, degree_eq_card hA]
    rfl
  refine le_trans (P.toOuterMeasure.mono hsub) ?_
  refine le_trans (MeasureTheory.measure_biUnion_finset_le (μ := P.toOuterMeasure) univ _) ?_
  refine (sum_le_sum fun j _ => hj j).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

theorem probeK_cost {α : Type} (u : Fin n) (f : (Fin n → Bool) → Prog (KQ n) (KR n) α) (b : ℕ)
    (hf : ∀ V, CostLE (kqCost n) (f V) b) :
    ∀ (m : ℕ) (W : Fin n → Bool), CostLE (kqCost n) (probeK u m W f) (m * 2 + b) := by
  intro m
  induction m with
  | zero => intro W; simpa [probeK] using hf W
  | succ m ih =>
    intro W
    refine CostLE.query _ _ _ ?_ fun Y => ?_
    · simp only [kqCost]
      omega
    · refine CostLE.mono (kqCost n) (ih _) ?_
      simp only [kqCost]
      omega

theorem loopK_cost : ∀ (r : ℕ) (acc : ℤ),
    CostLE (kqCost n) (loopK n r acc) (r * (mfCalls n * (4 * reps n) + reps n * 2)) := by
  intro r
  induction r with
  | zero => intro acc; exact CostLE.pure _ _
  | succ r ih =>
    intro acc
    set c := mfCalls n * (4 * reps n) with hc
    have e : (r + 1) * (c + reps n * 2) = r * (c + reps n * 2) + c + reps n * 2 := by ring
    refine CostLE.query _ _ _ ?_ fun u => ?_
    · simp only [kqCost, ← hc]
      omega
    · refine CostLE.mono (kqCost n) (probeK_cost u _ (r * (c + reps n * 2)) (fun V => ih _) _ _) ?_
      simp only [kqCost, ← hc]
      omega

variable [NeZero n]

theorem loopK_fail (A : Weights n) (η t : ℝ≥0∞)
    (hread : ∀ u, (lawN ans u (reps n) fun _ => false).toOuterMeasure {V | cntK V ≠ degree A u} ≤ η)
    (hfind : (ans .find : PMF (Fin n)).toOuterMeasure {u | degree A u ≠ minDegree A} ≤ t) :
    ∀ (r : ℕ) (acc : ℤ), minDegree A ≤ acc →
      (outLaw ans (loopK n r acc)).toOuterMeasure {x | x ≠ minDegree A}
        ≤ (if acc = minDegree A then 0 else t ^ r) + r * η := by
  classical
  intro r
  induction r with
  | zero =>
    intro acc _
    rw [loopK, outLaw_pure, PMF.toOuterMeasure_pure_apply]
    by_cases h : acc = minDegree A <;> simp [h]
  | succ r ih =>
    intro acc hacc
    set c : ℝ≥0∞ := if acc = minDegree A then 0 else t ^ r with hc
    have hstep : ∀ u : Fin n,
        ((lawN ans u (reps n) fun _ => false).bind fun V => outLaw ans (loopK n r (min acc (cntK V)))).toOuterMeasure
          {x | x ≠ minDegree A}
        ≤ (r * η + η) + {u : Fin n | degree A u ≠ minDegree A}.indicator (fun _ => c) u := by
      intro u
      set c' : ℝ≥0∞ := (if min acc (degree A u) = minDegree A then 0 else t ^ r) + r * η with hc'
      have hmd : minDegree A ≤ degree A u := minDegree_le_degree A u
      have h1 : ((lawN ans u (reps n) fun _ => false).bind fun V =>
            outLaw ans (loopK n r (min acc (cntK V)))).toOuterMeasure {x | x ≠ minDegree A} ≤ c' + 1 * η := by
        rw [PMF.toOuterMeasure_bind_apply]
        refine (tsum_le_add_mass _ _ c' 1 {V | cntK V ≠ degree A u} fun V => ?_).trans
          (add_le_add le_rfl (mul_le_mul' le_rfl (hread u)))
        by_cases hV : cntK V = degree A u
        · rw [hV]
          exact (ih _ (le_min hacc hmd)).trans le_self_add
        · rw [Set.indicator_of_mem (by simpa using hV)]
          refine le_trans ?_ le_add_self
          refine (MeasureTheory.OuterMeasure.mono _ (Set.subset_univ _)).trans (le_of_eq ?_)
          exact (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)
      refine h1.trans ?_
      rw [one_mul]
      have h2 : c' ≤ r * η + {u : Fin n | degree A u ≠ minDegree A}.indicator (fun _ => c) u := by
        by_cases hu : degree A u = minDegree A
        · have : min acc (degree A u) = minDegree A := by
            rw [hu]
            exact min_eq_right hacc
          simp [hc', this]
        · rw [Set.indicator_of_mem (by simpa using hu), hc', add_comm]
          refine add_le_add le_rfl ?_
          by_cases ha : acc = minDegree A
          · have : min acc (degree A u) = minDegree A := by
              rw [ha]
              exact min_eq_left hmd
            simp [this]
          · rw [hc, if_neg ha]
            split_ifs <;> simp
      refine (add_le_add h2 le_rfl).trans (le_of_eq ?_)
      ring
    rw [loopK, outLaw_query, PMF.toOuterMeasure_bind_apply]
    simp_rw [outLaw_probeK]
    refine (tsum_le_add_mass _ _ _ c _ hstep).trans ?_
    refine (add_le_add le_rfl (mul_le_mul' le_rfl hfind)).trans ?_
    have e : ((r + 1 : ℕ) : ℝ≥0∞) * η = r * η + η := by
      push_cast
      ring
    rw [e, add_comm]
    refine add_le_add ?_ le_rfl
    rw [hc]
    split_ifs
    · simp
    · rw [pow_succ]

/-- **Proposition 11 (README Section 12).** With answers modulo `K ≥ 3`, the program `degKProg` outputs the minimum
degree of a simple graph with probability at least `2/3`, and every run makes at most
`(1136 √n + 24) (⌈log₂ n⌉ + 11)` cut queries. -/
theorem modK_upper_bound (K : ℕ) [NeZero K] (hK : 3 ≤ K) (A : Weights n) (hA : IsSimple A)
    (hp : ProbeSpec K A ans) (hf : NoisyFindSpec A ans) :
    (eval ans (kqCost n) (degKProg n)).toOuterMeasure {x | x.1 ≠ minDegree A} ≤ 1 / 3 ∧
    ∀ x ∈ (eval ans (kqCost n) (degKProg n)).support,
      (x.2 : ℝ) ≤ (1136 * Real.sqrt n + 24) * (Nat.clog 2 n + 11) := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨?_, fun x hx => ?_⟩
  swap
  · have h1 := cost_le_of_mem_support ans (kqCost n) (loopK_cost (n := n) 4 n) x hx
    have h2 := mfCalls_le n hn
    have h3 : (x.2 : ℝ) ≤ ((4 * (mfCalls n * (4 * reps n) + reps n * 2) : ℕ) : ℝ) := by exact_mod_cast h1
    have h4 : (reps n : ℝ) = Nat.clog 2 n + 11 := by
      unfold reps
      push_cast
      ring
    push_cast at h3
    rw [h4] at h3
    have h5 : (0 : ℝ) ≤ Nat.clog 2 n + 11 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h2 h5]
  set η : ℝ := n * (1 / 4) ^ reps n with hη
  have hη0 : 0 ≤ η := by positivity
  have hpow : (2048 : ℝ) * n ≤ 2 ^ reps n := by
    have h1 : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
    have h2 : (n : ℝ) ≤ 2 ^ Nat.clog 2 n := by exact_mod_cast h1
    unfold reps
    rw [pow_add]
    nlinarith
  have hinv : (1 / 2 : ℝ) ^ reps n ≤ 1 / (2048 * n) := by
    rw [div_pow, one_pow]
    exact one_div_le_one_div_of_le (by positivity) hpow
  have hquarter : (1 / 4 : ℝ) ^ reps n = ((1 / 2) ^ reps n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hsqrt : Real.sqrt η = Real.sqrt n * (1 / 2) ^ reps n := by
    rw [hη, hquarter, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]
  have hsmall : η ≤ 1 / 2048 := by
    have h1 : (1 / 4 : ℝ) ^ reps n ≤ (1 / (2048 * n)) ^ 2 := by
      rw [hquarter]
      exact pow_le_pow_left₀ (by positivity) hinv 2
    have h2 : η ≤ n * (1 / (2048 * n)) ^ 2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    have h3 : (n : ℝ) * (1 / (2048 * n)) ^ 2 = 1 / (2048 ^ 2 * n) := by
      field_simp
    rw [h3] at h2
    exact h2.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith))
  have hfail : 1 / 2 + 4 * mfCalls n * Real.sqrt η ≤ 2 / 3 := by
    have h1 : (mfCalls n : ℝ) ≤ 72 * Real.sqrt n := by
      have h := mfCalls_le n hn
      have : 1 ≤ Real.sqrt n := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_le_sqrt hnr
      linarith
    have h2 : Real.sqrt η ≤ Real.sqrt n * (1 / (2048 * n)) := by
      rw [hsqrt]
      exact mul_le_mul_of_nonneg_left hinv (Real.sqrt_nonneg _)
    have h3 : (mfCalls n : ℝ) * Real.sqrt η ≤ 72 * Real.sqrt n * (Real.sqrt n * (1 / (2048 * n))) :=
      mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
    have h4 : 72 * Real.sqrt n * (Real.sqrt n * (1 / (2048 * n))) = 72 / 2048 := by
      have h5 := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) n)
      have h6 : (n : ℝ) ≠ 0 := by positivity
      field_simp
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith
  have hread : ∀ u, (lawN ans u (reps n) fun _ => false).toOuterMeasure {V | cntK V ≠ degree A u}
      ≤ ENNReal.ofReal η := fun u => read_fail ans K hK A hA hp u _
  have hfind : (ans .find : PMF (Fin n)).toOuterMeasure {u | degree A u ≠ minDegree A}
      ≤ ENNReal.ofReal (2 / 3) := (hf η hη0 hread).trans (ENNReal.ofReal_le_ofReal hfail)
  have hmd : minDegree A ≤ (n : ℤ) := by
    refine (minDegree_le_degree A 0).trans ?_
    rw [degree_eq_card hA]
    exact_mod_cast (card_filter_le _ _).trans_eq (by simp)
  have h := loopK_fail ans A _ _ hread hfind 4 n hmd
  have e : (eval ans (kqCost n) (degKProg n)).toOuterMeasure {x | x.1 ≠ minDegree A}
      = (outLaw ans (loopK n 4 n)).toOuterMeasure {x | x ≠ minDegree A} := by
    rw [outLaw, PMF.toOuterMeasure_map_apply]
    rfl
  rw [e]
  refine h.trans ?_
  have h1 : (if (n : ℤ) = minDegree A then 0 else ENNReal.ofReal (2 / 3) ^ 4)
      ≤ ENNReal.ofReal ((2 / 3) ^ 4) := by
    split_ifs
    · exact bot_le
    · rw [ENNReal.ofReal_pow (by norm_num)]
  refine (add_le_add h1 le_rfl).trans ?_
  have e4 : ((4 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 4 := by simp
  have e3 : (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one]
    norm_num
  rw [e4, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by positivity), e3]
  refine ENNReal.ofReal_le_ofReal ?_
  have : (2 / 3 : ℝ) ^ 4 = 16 / 81 := by norm_num
  linarith

end Program

/-! ## Moduli divisible by four -/

/-- The circuit of Section 11 with all multipliers scaled by `K / 4`. -/
noncomputable def degAlgK {n : ℕ} (K : ℕ) (u : Fin n) : QAlg n 4 (Sg n) :=
  { degAlg u with z := fun s => ((K / 4 : ℕ) : ℤ) * (degAlg u).z s }

theorem degAlgK_acc {n : ℕ} (K : ℕ) [NeZero K] (hK : 4 ∣ K) (u : Fin n) (A : Weights n) (d : ℤ) :
    (degAlgK K u).acc K A d = (degAlg u).acc 4 A d := by
  have hph : ∀ s, (degAlgK K u).phase K A s = (degAlg u).phase 4 A s := by
    intro s
    obtain ⟨m, hm⟩ := hK
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact NeZero.ne K (by simpa using hm)
    have h4 : K / 4 = m := by omega
    have hx : (degAlgK K u).x s = (degAlg u).x s := rfl
    have hz : (degAlgK K u).z s = ((K / 4 : ℕ) : ℤ) * (degAlg u).z s := rfl
    unfold QAlg.phase
    rw [hx, hz, h4]
    congr 1
    have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    rw [hm]
    push_cast
    field_simp
  have hst : ∀ (t : ℕ) (ht : t ≤ 4), (degAlgK K u).state K A t ht = (degAlg u).state 4 A t ht := by
    intro t
    induction t with
    | zero => intro ht; rfl
    | succ t ih =>
      intro ht
      simp only [QAlg.state, hph, ih]
      rfl
  unfold QAlg.acc
  rw [hst]
  rfl

/-- The answer law of the degree evaluation is the output law of the scaled circuit at modulus `K`. -/
def EvalSpecK {n : ℕ} [NeZero n] (K : ℕ) (A : Weights n) (ans : (q : DQ n) → PMF (DR n q)) : Prop :=
  ∀ u (d : ℤ), ans (.evalDeg u) d = ENNReal.ofReal ((degAlgK K u).acc K A d)

/-- **Proposition 11, `4 ∣ K`.** `O(√n)` cut queries with answers modulo `K` suffice. -/
theorem modK_upper_bound_four {n : ℕ} [NeZero n] (K : ℕ) [NeZero K] (hK : 4 ∣ K) (A : Weights n)
    (hA : IsSimple A) (ans : (q : DQ n) → PMF (DR n q)) (hf : FindSpec A ans) (he : EvalSpecK K A ans) :
    (eval ans (dqCost n) (degProg n 1)).toOuterMeasure {x | x.1 ≠ minDegree A} ≤ 1 / 4 ∧
    ∀ x ∈ (eval ans (dqCost n) (degProg n 1)).support, (x.2 : ℝ) ≤ 568 * Real.sqrt n + 16 :=
  mod4_upper_bound A hA ans hf fun u d => by rw [he u d, degAlgK_acc K hK]

end CutQuery
