import Mathlib
import CycA
import CycB
import CycD
import CycE
/-! # the algorithmic statements of Theorems 3, 15, 18 and 20

Model.  `Prog I O α` is a call-counting oracle program: it returns an `α`, may charge own steps (`tick`)
and may query an oracle `I → O` whose answers carry a step count.  `Tower` is a chain of levels
`0, 1, ..., L`: level `0` is a stand-alone algorithm (Gauss reduction over `Q`), level `i+1` is a program
that uses the algorithm of level `i` as its oracle.  `solve i` is the composed algorithm of level `i`.

Cited primitives (hypotheses, never axioms): `BaseSpec` and `StepSpec` (output guarantee and cost of one
level, from [1, Theorem A, Proposition 23.5(a), Lemma 23.6, Theorem 14.1] with the changes of the list
"Changes to the proof of [1]").  Proved here (ours): correctness of the chain induction, the cost
recurrence, its closed form, the chain-length bound, and the theorem statements.
-/

namespace CycG

/-! ## A. Call-counting oracle programs -/

/-- A program with oracle access: it returns, charges own steps, or queries the oracle. -/
inductive Prog (I O α : Type) : Type
  | ret : α → Prog I O α
  | tick : ℕ → Prog I O α → Prog I O α
  | query : I → (O → Prog I O α) → Prog I O α

/-- Result of running a program against an oracle: output, the queried inputs, own steps and the
steps charged by the oracle answers. -/
structure Trace (I α : Type) where
  res : α
  qs : List I
  own : ℕ
  osteps : ℕ

/-- Output and total cost of a trace. -/
def Trace.out {I α : Type} (t : Trace I α) : α × ℕ := (t.res, t.own + t.osteps)

/-- Run a program against an oracle `o` (answer and cost). -/
def Prog.trace {I O α : Type} (o : I → O × ℕ) : Prog I O α → Trace I α
  | .ret a => ⟨a, [], 0, 0⟩
  | .tick k p => ⟨(p.trace o).res, (p.trace o).qs, (p.trace o).own + k, (p.trace o).osteps⟩
  | .query i f => ⟨((f (o i).1).trace o).res, i :: ((f (o i).1).trace o).qs, ((f (o i).1).trace o).own,
      ((f (o i).1).trace o).osteps + (o i).2⟩

theorem Prog.osteps_eq {I O α : Type} (o : I → O × ℕ) (p : Prog I O α) :
    (p.trace o).osteps = ((p.trace o).qs.map fun y => (o y).2).sum := by
  induction p with
  | ret a => simp [Prog.trace]
  | tick k p ih => simpa [Prog.trace] using ih
  | query i f ih => simp [Prog.trace, ih (o i).1]; ring

/-- Oracle steps are at most (number of queries) times a uniform bound on the queried answers. -/
theorem Prog.osteps_le {I O α : Type} (o : I → O × ℕ) (p : Prog I O α) (T : ℕ)
    (h : ∀ y ∈ (p.trace o).qs, (o y).2 ≤ T) : (p.trace o).osteps ≤ (p.trace o).qs.length * T := by
  rw [Prog.osteps_eq]
  have := List.sum_le_length_nsmul ((p.trace o).qs.map fun y => (o y).2) T (by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact h y hy)
  simpa using this

/-! ## B. Towers, the chain induction and the cost recurrence -/

/-- A tower of algorithms: instances and outputs per level, the output guarantee `Good`, the instance size
`Sz` (bit length), a base algorithm and, at level `i+1`, a program using level `i` as its oracle. -/
structure Tower where
  Inst : ℕ → Type
  Out : ℕ → Type
  Good : (i : ℕ) → Inst i → Out i → Prop
  Sz : (i : ℕ) → Inst i → ℕ
  base : Inst 0 → Out 0 × ℕ
  step : (i : ℕ) → Inst (i + 1) → Prog (Inst i) (Out i) (Out (i + 1))

/-- The composed algorithm of level `i`: output and total number of steps. -/
def Tower.solve (T : Tower) : (i : ℕ) → T.Inst i → T.Out i × ℕ
  | 0 => T.base
  | i + 1 => fun x => ((T.step i x).trace (T.solve i)).out

/-- **Hypothesis (cited, [1, Theorem A at ring degree one]).** The base algorithm (Gauss reduction over `Q`)
satisfies the output guarantee and costs at most `M` times the bit length. -/
def BaseSpec (T : Tower) (M : ℕ) : Prop :=
  ∀ x : T.Inst 0, T.Good 0 x (T.base x).1 ∧ (T.base x).2 ≤ M * T.Sz 0 x

/-- **Hypothesis (cited, [1, Proposition 23.5(a), Lemma 23.6, Theorem 14.1], with the changes of items 1 to 15).**
One level: for every oracle whose answers satisfy the guarantee of level `i`, the program of level `i+1`
outputs a good answer, makes at most `q` queries, uses at most `b · Sz x` own steps, and queries instances of
size at most `g · Sz x`. -/
def StepSpec (T : Tower) (i q g b : ℕ) : Prop :=
  ∀ (x : T.Inst (i + 1)) (o : T.Inst i → T.Out i × ℕ), (∀ y, T.Good i y (o y).1) →
    T.Good (i + 1) x ((T.step i x).trace o).res ∧ ((T.step i x).trace o).qs.length ≤ q ∧
    ((T.step i x).trace o).own ≤ b * T.Sz (i + 1) x ∧
    ∀ y ∈ ((T.step i x).trace o).qs, T.Sz i y ≤ g * T.Sz (i + 1) x

theorem StepSpec.mono {T : Tower} {i q g b q' g' b' : ℕ} (h : StepSpec T i q g b) (hq : q ≤ q') (hg : g ≤ g')
    (hb : b ≤ b') : StepSpec T i q' g' b' := by
  intro x o ho
  obtain ⟨h1, h2, h3, h4⟩ := h x o ho
  refine ⟨h1, h2.trans hq, h3.trans (Nat.mul_le_mul_right _ hb), fun y hy => (h4 y hy).trans ?_⟩
  exact Nat.mul_le_mul_right _ hg

theorem BaseSpec.mono {T : Tower} {M M' : ℕ} (h : BaseSpec T M) (hM : M ≤ M') : BaseSpec T M' :=
  fun x => ⟨(h x).1, (h x).2.trans (Nat.mul_le_mul_right _ hM)⟩

/-- **Chain induction (correctness and cost recurrence).** If the base and the first `L` levels satisfy
the cited specifications with the constant `M ≥ 1`, then for every level `i ≤ L` the composed algorithm
is correct on every instance and uses at most `(i+1) M^(2i+1) s` steps on instances of size at most `s`. -/
theorem solve_good_cost (T : Tower) (M L : ℕ) (hM : 1 ≤ M) (hB : BaseSpec T M)
    (hS : ∀ i < L, StepSpec T i M M M) :
    ∀ i ≤ L, ∀ (x : T.Inst i) (s : ℕ), T.Sz i x ≤ s →
      T.Good i x (T.solve i x).1 ∧ (T.solve i x).2 ≤ (i + 1) * M ^ (2 * i + 1) * s := by
  intro i
  induction i with
  | zero =>
    intro _ x s hs
    obtain ⟨h1, h2⟩ := hB x
    refine ⟨h1, ?_⟩
    simp only [Tower.solve]
    calc (T.base x).2 ≤ M * T.Sz 0 x := h2
      _ ≤ M * s := Nat.mul_le_mul_left _ hs
      _ = (0 + 1) * M ^ (2 * 0 + 1) * s := by ring
  | succ i ih =>
    intro hi x s hs
    have hgood : ∀ y, T.Good i y (T.solve i y).1 := fun y => (ih (by omega) y _ le_rfl).1
    obtain ⟨h1, h2, h3, h4⟩ := hS i (by omega) x (T.solve i) hgood
    refine ⟨h1, ?_⟩
    have hosteps : ((T.step i x).trace (T.solve i)).osteps ≤
        ((T.step i x).trace (T.solve i)).qs.length * ((i + 1) * M ^ (2 * i + 1) * (M * s)) := by
      apply Prog.osteps_le
      intro y hy
      exact (ih (by omega) y (M * s) ((h4 y hy).trans (Nat.mul_le_mul_left _ hs))).2
    have hq : ((T.step i x).trace (T.solve i)).qs.length * ((i + 1) * M ^ (2 * i + 1) * (M * s)) ≤
        M * ((i + 1) * M ^ (2 * i + 1) * (M * s)) := Nat.mul_le_mul_right _ h2
    have hown : ((T.step i x).trace (T.solve i)).own ≤ M * s := h3.trans (Nat.mul_le_mul_left _ hs)
    have hMp : M ≤ M ^ (2 * (i + 1) + 1) := by
      calc M = M ^ 1 := (pow_one M).symm
        _ ≤ M ^ (2 * (i + 1) + 1) := Nat.pow_le_pow_right hM (by omega)
    show ((T.step i x).trace (T.solve i)).own + ((T.step i x).trace (T.solve i)).osteps ≤ _
    calc _ ≤ M * s + M * ((i + 1) * M ^ (2 * i + 1) * (M * s)) := by omega
      _ = M * s + (i + 1) * M ^ (2 * (i + 1) + 1) * s := by ring
      _ ≤ M ^ (2 * (i + 1) + 1) * s + (i + 1) * M ^ (2 * (i + 1) + 1) * s := by
          have := Nat.mul_le_mul_right s hMp
          omega
      _ = (i + 1 + 1) * M ^ (2 * (i + 1) + 1) * s := by ring

/-- Closed form with `M ≥ L + 1`: cost at most `M^(2L+2) s`. -/
theorem solve_cost_pow (T : Tower) (M L : ℕ) (hM : L + 1 ≤ M) (hB : BaseSpec T M)
    (hS : ∀ i < L, StepSpec T i M M M) (x : T.Inst L) (s : ℕ) (hs : T.Sz L x ≤ s) :
    T.Good L x (T.solve L x).1 ∧ (T.solve L x).2 ≤ M ^ (2 * L + 2) * s := by
  have hM1 : 1 ≤ M := by omega
  obtain ⟨h1, h2⟩ := solve_good_cost T M L hM1 hB hS L le_rfl x s hs
  refine ⟨h1, h2.trans ?_⟩
  calc (L + 1) * M ^ (2 * L + 1) * s ≤ M * M ^ (2 * L + 1) * s :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hM)
    _ = M ^ (2 * L + 2) * s := by ring

/-! ## C. Degree chains: the number of levels -/

/-- Degrees `D 0 ≤ ... ≤ D t` of the chain of subfields (steps of degree between `2` and `r`). -/
structure DegChain (r t : ℕ) (D : ℕ → ℕ) : Prop where
  base : 1 ≤ D 0
  step : ∀ i < t, 2 * D i ≤ D (i + 1) ∧ D (i + 1) ≤ r * D i

theorem DegChain.two_pow_le {r t : ℕ} {D : ℕ → ℕ} (h : DegChain r t D) :
    ∀ k ≤ t, 2 ^ k * D 0 ≤ D k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have := (h.step k (by omega)).1
    calc 2 ^ (k + 1) * D 0 = 2 * (2 ^ k * D 0) := by ring
      _ ≤ 2 * D k := Nat.mul_le_mul_left _ (ih (by omega))
      _ ≤ D (k + 1) := this

/-- The number of nontrivial steps is at most `log₂` of the top degree. -/
theorem DegChain.length_le {r t : ℕ} {D : ℕ → ℕ} (h : DegChain r t D) : 2 ^ t ≤ D t := by
  have := h.two_pow_le t le_rfl
  have h1 := h.base
  calc 2 ^ t ≤ 2 ^ t * D 0 := Nat.le_mul_of_pos_right _ h1
    _ ≤ D t := this

/-- A chain of divisors with prime quotients at most `r` and `D 0 = 1` is a degree chain. -/
theorem degChain_of_prime_chain {r t : ℕ} {D : ℕ → ℕ} (h0 : D 0 = 1)
    (h : ∀ i < t, D i ∣ D (i + 1) ∧ (D (i + 1) / D i).Prime ∧ D (i + 1) / D i ≤ r) :
    DegChain r t D := by
  have hpos : ∀ i ≤ t, 1 ≤ D i := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ i ih =>
      intro hi
      obtain ⟨hd, hp, -⟩ := h i (by omega)
      have e : D (i + 1) = D i * (D (i + 1) / D i) := (Nat.mul_div_cancel' hd).symm
      have := ih (by omega)
      have h2 := hp.two_le
      rw [e]; nlinarith
  refine ⟨by omega, fun i hi => ?_⟩
  obtain ⟨hd, hp, hr⟩ := h i hi
  have e : D (i + 1) = D i * (D (i + 1) / D i) := (Nat.mul_div_cancel' hd).symm
  have h2 := hp.two_le
  have := hpos i (by omega)
  constructor
  · rw [e]; nlinarith
  · calc D (i + 1) = D i * (D (i + 1) / D i) := e
      _ ≤ D i * r := Nat.mul_le_mul_left _ hr
      _ = r * D i := by ring

/-- Smooth conductors: the chain of divisors `d_i` (CycE) gives, after dropping the steps that do not change
the degree of `Q(ζ_{d_i})^+`, a degree chain with steps of degree at most `P(c)` and `2^t ≤ φ(c)`. -/
theorem isChain_degChain {c t : ℕ} {d p : ℕ → ℕ} (h : CycE.IsChain c t d p) (hc : c ≠ 0) :
    ∀ j ≤ t, ∃ t' ≤ j, ∃ D : ℕ → ℕ, D 0 = (d 0).totient ∧ D t' = (d j).totient ∧
      ∀ i < t', 2 * D i ≤ D (i + 1) ∧ D (i + 1) ≤ CycE.bigP c * D i := by
  intro j
  induction j with
  | zero => intro _; exact ⟨0, le_rfl, fun _ => (d 0).totient, rfl, rfl, fun i hi => absurd hi (by omega)⟩
  | succ j ih =>
    intro hj
    obtain ⟨t', ht', D, hD0, hDt, hDs⟩ := ih (by omega)
    have h19 := CycE.lemma19b_degree h hc (i := j + 1) (by omega) hj
    have hpr := (h.prime_le hc (i := j + 1) (by omega) hj)
    have hP2 := hpr.1.two_le
    have hpos : 0 < (d j).totient := Nat.totient_pos.2 (h.pos hc (by omega))
    simp only [Nat.add_sub_cancel] at h19
    by_cases heq : (d (j + 1)).totient = (d j).totient
    · exact ⟨t', by omega, D, hD0, by rw [hDt, heq], hDs⟩
    · have h2 : 2 * (d j).totient ≤ (d (j + 1)).totient := by
        rcases h19.1 with h1 | h1
        · rw [h1]; nlinarith
        · rw [h1] at heq ⊢
          have : p (j + 1) - 1 ≠ 1 := fun e => heq (by rw [e]; simp)
          have : 2 ≤ p (j + 1) - 1 := by omega
          nlinarith
      refine ⟨t' + 1, by omega, fun i => if i ≤ t' then D i else (d (j + 1)).totient, by simp [hD0],
        by simp, fun i hi => ?_⟩
      by_cases hit : i < t'
      · have := hDs i hit
        simp only [show i ≤ t' by omega, show i + 1 ≤ t' by omega, if_true]
        exact this
      · have hit' : i = t' := by omega
        subst hit'
        simp only [le_refl, if_true, show ¬ (i + 1 ≤ i) by omega, if_false]
        rw [hDt]
        exact ⟨h2, h19.2⟩

theorem exists_degChain_smooth (c : ℕ) (hc : 1 ≤ c) :
    ∃ t D, DegChain (CycE.bigP c) t D ∧ D t = c.totient := by
  obtain ⟨t, d, p, hch⟩ := CycE.exists_chain c hc
  obtain ⟨t', -, D, hD0, hDt, hDs⟩ := isChain_degChain hch (by omega) t le_rfl
  have hpos : 0 < (d 0).totient := Nat.totient_pos.2 (hch.pos (by omega) (Nat.zero_le _))
  refine ⟨t', D, ⟨by omega, hDs⟩, by rw [hDt, hch.top]⟩

theorem exists_degChain_prime (p : ℕ) (hp : 5 ≤ p) :
    ∃ t D, DegChain (CycD.bigP ((p - 1) / 2)) t D ∧ D t = (p - 1) / 2 := by
  obtain ⟨t, D, h0, ht, hs⟩ := CycD.chain_exists ((p - 1) / 2) (by omega)
  exact ⟨t, D, degChain_of_prime_chain h0 hs, ht⟩

/-! ## D. The generic algorithmic statement (Theorems 3(a) and 15(a)) -/

/-- Real cost bound: for `m ≥ 1`, `L ≤ log₂ (2n)`, `m^(C1 (2L+2)) ≤ 2^(4 C1 log₂(2n) log₂ m)`. -/
theorem pow_to_rpow (m C1 L n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hL : 2 ^ L ≤ 2 * n) :
    ((m : ℝ) ^ (C1 * (2 * L + 2))) ≤ (2 : ℝ) ^ (4 * (C1 : ℝ) * Real.logb 2 (2 * n) * Real.logb 2 m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hlb : (L : ℝ) ≤ Real.logb 2 (2 * n) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    simpa using (by exact_mod_cast hL : ((2 : ℝ) ^ L) ≤ 2 * n)
  have hl1 : 1 ≤ Real.logb 2 (2 * n) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simp; linarith
  have hlm : 0 ≤ Real.logb 2 m := Real.logb_nonneg (by norm_num) (by exact_mod_cast hm)
  have e : (m : ℝ) ^ (C1 * (2 * L + 2)) = (2 : ℝ) ^ (Real.logb 2 m * ((C1 * (2 * L + 2) : ℕ) : ℝ)) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hm0, Real.rpow_natCast]
  rw [e]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  have hC : (0 : ℝ) ≤ C1 := Nat.cast_nonneg _
  have : (C1 : ℝ) * (2 * L + 2) ≤ 4 * C1 * Real.logb 2 (2 * n) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left this hlm]

/-- **Generic algorithmic statement.** Let `L` levels satisfy `2^L ≤ 2n` and let `m ≥ 2n`.  If the base and
every step satisfy the cited specifications with constant `m^C1`, then on every instance of the top level of
size at most `β` the composed algorithm outputs a good answer using at most
`2^(4 C1 log₂(2n) log₂ m) · β` steps. -/
theorem alg_generic (T : Tower) (n m C1 L : ℕ) (hn : 1 ≤ n) (hL : 2 ^ L ≤ 2 * n) (hm : 2 * n ≤ m)
    (hC1 : 1 ≤ C1) (hB : BaseSpec T (m ^ C1)) (hS : ∀ i < L, StepSpec T i (m ^ C1) (m ^ C1) (m ^ C1))
    (x : T.Inst L) (β : ℕ) (hx : T.Sz L x ≤ β) :
    T.Good L x (T.solve L x).1 ∧
      (((T.solve L x).2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (4 * (C1 : ℝ) * Real.logb 2 (2 * n) * Real.logb 2 m) * β := by
  have hm1 : 1 ≤ m := by omega
  have hLM : L + 1 ≤ m ^ C1 := by
    have h1 : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
    calc L + 1 ≤ 2 ^ L := h1
      _ ≤ 2 * n := hL
      _ ≤ m := hm
      _ ≤ m ^ C1 := by
        calc m = m ^ 1 := (pow_one m).symm
          _ ≤ m ^ C1 := Nat.pow_le_pow_right hm1 hC1
  obtain ⟨h1, h2⟩ := solve_cost_pow T (m ^ C1) L hLM hB hS x β hx
  refine ⟨h1, ?_⟩
  have h3 : (((T.solve L x).2 : ℕ) : ℝ) ≤ ((m ^ C1) ^ (2 * L + 2) * β : ℕ) := by exact_mod_cast h2
  refine h3.trans ?_
  push_cast
  rw [← pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_to_rpow m C1 L n hm1 hn hL) (Nat.cast_nonneg _)

/-! ## E. `m*` monotonicity and the statements of Theorems 3 and 15 -/

/-- The inner (rank-two, `k = 0`) parameter is at most the outer one: ranks do not compound. -/
theorem mStar_mono_k (C n k r : ℕ) (hn : 1 ≤ n) : CycB.mStar C n 0 r ≤ CycB.mStar C n k r := by
  unfold CycB.mStar
  apply Nat.mul_le_mul
  · apply Nat.pow_le_pow_right (by omega)
    apply Nat.mul_le_mul_left
    exact Nat.pow_le_pow_left (by omega) 2
  · apply Nat.pow_le_pow_right (by omega)
    apply Nat.mul_le_mul_left
    exact Nat.pow_le_pow_left (by omega) 4

theorem mstar_mono_k (C : ℝ) (hC : 0 ≤ C) (n k r : ℕ) (hn : 1 ≤ n) :
    CycD.mstar C n 0 r ≤ CycD.mstar C n k r := by
  unfold CycD.mstar
  apply Nat.ceil_mono
  unfold CycD.mstarReal
  have h2n : (1 : ℝ) ≤ 2 * n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  apply mul_le_mul
  · apply Real.rpow_le_rpow_of_exponent_le h2n
    apply mul_le_mul_of_nonneg_left _ hC
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    simp only [Nat.cast_zero, zero_add]
    nlinarith
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply mul_le_mul_of_nonneg_left _ hC
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    simp only [Nat.cast_zero, zero_add]
    nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) r) 3, pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 3,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) r)]
  · exact Real.rpow_nonneg (by norm_num) _
  · exact Real.rpow_nonneg (by linarith) _

theorem two_n_le_mstar (C : ℝ) (hC : 1 ≤ C) (n k r : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k + r) :
    2 * n ≤ CycD.mstar C n k r := by
  unfold CycD.mstar
  have h2n : (1 : ℝ) ≤ 2 * n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hk' : (1 : ℝ) ≤ (k : ℝ) + r := by exact_mod_cast hk
  have h1 : (1 : ℝ) ≤ C * ((k : ℝ) + r) ^ 2 := by nlinarith
  have h2 : (2 * (n : ℝ)) ≤ CycD.mstarReal C n k r := by
    unfold CycD.mstarReal
    have a : (2 * (n : ℝ)) ≤ (2 * (n : ℝ)) ^ (C * ((k : ℝ) + r) ^ 2) := by
      calc (2 * (n : ℝ)) = (2 * (n : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h2n h1
    have b : (1 : ℝ) ≤ (2 : ℝ) ^ (C * ((k : ℝ) + r) ^ 4) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    nlinarith
  have := h2.trans (Nat.le_ceil (CycD.mstarReal C n k r))
  exact_mod_cast this

/-- The two forms of the step bound of Theorem 3(a): from `S ≤ 2^(C' ℓ M) β` (with `m = 2^M`) to the shape of
`CycB.ThmAOracleCost` and to `2^(2 C' M²) β^C'`. -/
theorem cost_forms (C' : ℝ) (hC' : 1 ≤ C') (n m : ℕ) (hn : 1 ≤ n) (hm : 2 * n ≤ m) (β : ℕ) (hβ : 1 ≤ β) :
    (2 : ℝ) ^ (C' * Real.logb 2 (2 * n) * Real.logb 2 m) * β ≤
      (2 : ℝ) ^ (C' * Real.logb 2 (2 * n) * Real.logb 2 m) * ((m : ℝ) * β) ^ C' ∧
    (2 : ℝ) ^ (C' * Real.logb 2 (2 * n) * Real.logb 2 m) * ((m : ℝ) * β) ^ C' ≤
      (2 : ℝ) ^ (2 * C' * (Real.logb 2 m) ^ 2) * (β : ℝ) ^ C' := by
  have hm1 : (2 : ℝ) ≤ m := by
    have : 2 ≤ m := by omega
    exact_mod_cast this
  have hβ1 : (1 : ℝ) ≤ β := by exact_mod_cast hβ
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc (β : ℝ) = (β : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (β : ℝ) ^ C' := Real.rpow_le_rpow_of_exponent_le hβ1 hC'
      _ ≤ ((m : ℝ) * β) ^ C' := by
          apply Real.rpow_le_rpow (by linarith) _ (by linarith)
          nlinarith
  · have hlog : Real.logb 2 (2 * n) ≤ Real.logb 2 m := by
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      exact_mod_cast hm
    have hM : 1 ≤ Real.logb 2 m := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; simpa using hm1
    have hmm : ((2 : ℝ) ^ Real.logb 2 m) = (m : ℝ) :=
      Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
    have := CycB.steps_simplify C' (Real.logb 2 (2 * n)) (Real.logb 2 m) β (by linarith) hlog hM hβ1
    rw [hmm] at this
    exact this

/-! ### Theorem 3 (smooth conductors), algorithmic statement -/

/-- **Theorem 3(a), algorithmic statement (chain induction).** Let `c ≥ 3`, `n = φ(c)`, `r = P(c)`,
`m* = mStar C n k r`, and let `t` and `D` be the degree chain of `Q(ζ_c)^+` (steps of degree at most `r`,
`D t = n`).  Let `T` be the tower of the algorithms: level `0` over `Q`, levels `1..t` the rank-two
algorithms over the fields of the chain, each using the level below as oracle, and level `t+1` the
algorithm over `O_E` on the lattice of rank `2k`.  Assume the specifications of the cited primitives: the
rank-two levels with `m_in = mStar C n 0 r` (item 13) and the outer level with `m*` (item 9).  Then the
output is correct and the number of steps with a Gaussian sampling oracle is at most
`2^(C' log₂(2n) log₂ m*) (m* β)^C'` and at most `2^(2 C' log₂² m*) β^C'`, `C' = 4 C1`. -/
theorem theorem3_algorithm (T : Tower) (C k C1 r t : ℕ) (D : ℕ → ℕ) (hr : 1 ≤ r) (hC : 1 ≤ C) (hC1 : 1 ≤ C1)
    (n : ℕ) (hn : 1 ≤ n) (hch : DegChain r t D) (hDt : D t = n)
    (hB : BaseSpec T (CycB.mStar C n 0 r ^ C1))
    (hIn : ∀ i < t, StepSpec T i (CycB.mStar C n 0 r ^ C1) (CycB.mStar C n 0 r ^ C1) (CycB.mStar C n 0 r ^ C1))
    (hOut : StepSpec T t (CycB.mStar C n k r ^ C1) (CycB.mStar C n k r ^ C1) (CycB.mStar C n k r ^ C1))
    (x : T.Inst (t + 1)) (β : ℕ) (hβ : 1 ≤ β) (hx : T.Sz (t + 1) x ≤ β) :
    T.Good (t + 1) x (T.solve (t + 1) x).1 ∧
    (((T.solve (t + 1) x).2 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (4 * (C1 : ℝ) * Real.logb 2 (2 * n) * Real.logb 2 (CycB.mStar C n k r)) *
        ((CycB.mStar C n k r : ℝ) * β) ^ (4 * (C1 : ℝ)) ∧
    (((T.solve (t + 1) x).2 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (2 * (4 * (C1 : ℝ)) * (Real.logb 2 (CycB.mStar C n k r)) ^ 2) * (β : ℝ) ^ (4 * (C1 : ℝ)) := by
  have hKr : 1 ≤ k + r := by omega
  have hm := CycB.two_n_le_mStar C n k r hn hC hKr
  have hmono := mStar_mono_k C n k r hn
  have hL : 2 ^ (t + 1) ≤ 2 * n := by
    have := hch.length_le
    rw [hDt] at this
    calc 2 ^ (t + 1) = 2 * 2 ^ t := by ring
      _ ≤ 2 * n := Nat.mul_le_mul_left _ this
  have hS : ∀ i < t + 1, StepSpec T i (CycB.mStar C n k r ^ C1) (CycB.mStar C n k r ^ C1)
      (CycB.mStar C n k r ^ C1) := by
    intro i hi
    by_cases hit : i < t
    · exact (hIn i hit).mono (Nat.pow_le_pow_left hmono C1) (Nat.pow_le_pow_left hmono C1)
        (Nat.pow_le_pow_left hmono C1)
    · have : i = t := by omega
      subst this
      exact hOut
  have hB' : BaseSpec T (CycB.mStar C n k r ^ C1) := hB.mono (Nat.pow_le_pow_left hmono C1)
  obtain ⟨h1, h2⟩ := alg_generic T n (CycB.mStar C n k r) C1 (t + 1) hn hL hm hC1 hB' hS x β hx
  have hf := cost_forms (4 * (C1 : ℝ)) (by have : (1 : ℝ) ≤ C1 := by exact_mod_cast hC1
                                           linarith) n _ hn hm β hβ
  exact ⟨h1, h2.trans hf.1, h2.trans (hf.1.trans hf.2)⟩

/-! ### Theorem 15 (prime conductors), algorithmic statement -/

/-- The common core of Theorems 3(a) and 15(a): outer level with `m`, inner levels with `mIn ≤ m`, `t + 1`
levels with `2^(t+1) ≤ 2n`. -/
theorem alg_outer_inner (T : Tower) (n m mIn C1 t : ℕ) (hn : 1 ≤ n) (hL : 2 ^ (t + 1) ≤ 2 * n)
    (hm : 2 * n ≤ m) (hmono : mIn ≤ m) (hC1 : 1 ≤ C1)
    (hB : BaseSpec T (mIn ^ C1)) (hIn : ∀ i < t, StepSpec T i (mIn ^ C1) (mIn ^ C1) (mIn ^ C1))
    (hOut : StepSpec T t (m ^ C1) (m ^ C1) (m ^ C1))
    (x : T.Inst (t + 1)) (β : ℕ) (hβ : 1 ≤ β) (hx : T.Sz (t + 1) x ≤ β) :
    T.Good (t + 1) x (T.solve (t + 1) x).1 ∧
    (((T.solve (t + 1) x).2 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (4 * (C1 : ℝ) * Real.logb 2 (2 * n) * Real.logb 2 m) * ((m : ℝ) * β) ^ (4 * (C1 : ℝ)) ∧
    (((T.solve (t + 1) x).2 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (2 * (4 * (C1 : ℝ)) * (Real.logb 2 m) ^ 2) * (β : ℝ) ^ (4 * (C1 : ℝ)) := by
  have hS : ∀ i < t + 1, StepSpec T i (m ^ C1) (m ^ C1) (m ^ C1) := by
    intro i hi
    by_cases hit : i < t
    · exact (hIn i hit).mono (Nat.pow_le_pow_left hmono C1) (Nat.pow_le_pow_left hmono C1)
        (Nat.pow_le_pow_left hmono C1)
    · have : i = t := by omega
      subst this
      exact hOut
  have hB' : BaseSpec T (m ^ C1) := hB.mono (Nat.pow_le_pow_left hmono C1)
  obtain ⟨h1, h2⟩ := alg_generic T n m C1 (t + 1) hn hL hm hC1 hB' hS x β hx
  have hf := cost_forms (4 * (C1 : ℝ)) (by have : (1 : ℝ) ≤ C1 := by exact_mod_cast hC1
                                           linarith) n _ hn hm β hβ
  exact ⟨h1, h2.trans hf.1, h2.trans (hf.1.trans hf.2)⟩

/-- Number of levels of the chain of `N = (p-1)/2`. -/
def tp (p : ℕ) : ℕ := ((p - 1) / 2).primeFactorsList.length

theorem tp_degChain (p : ℕ) (hp : 5 ≤ p) (r : ℕ) (hr : CycD.bigP ((p - 1) / 2) ≤ r) :
    DegChain r (tp p) (CycD.chainDeg ((p - 1) / 2)) ∧ CycD.chainDeg ((p - 1) / 2) (tp p) = (p - 1) / 2 := by
  refine ⟨degChain_of_prime_chain (CycD.chainDeg_zero _) fun i hi => ?_, CycD.chainDeg_last _ (by omega)⟩
  obtain ⟨a, b, c⟩ := CycD.chainDeg_step ((p - 1) / 2) i hi
  exact ⟨a, b, c.trans hr⟩

theorem two_pow_tp_succ (p : ℕ) (hp : 5 ≤ p) : 2 ^ (tp p + 1) ≤ 2 * (p - 1) := by
  have h := (tp_degChain p hp _ le_rfl).1.length_le
  rw [(tp_degChain p hp _ le_rfl).2] at h
  calc 2 ^ (tp p + 1) = 2 * 2 ^ tp p := by ring
    _ ≤ 2 * ((p - 1) / 2) := Nat.mul_le_mul_left _ h
    _ ≤ 2 * (p - 1) := by omega

theorem bigP_pos (p : ℕ) (hp : 5 ≤ p) : 1 ≤ CycD.bigP ((p - 1) / 2) := by
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (show (p - 1) / 2 ≠ 1 by omega)
  have : q ≤ CycD.bigP ((p - 1) / 2) :=
    Finset.le_sup (f := id) (Nat.mem_primeFactors.2 ⟨hq, hqd, by omega⟩)
  have := hq.two_le
  omega

/-- The statements (a) of Theorem 15 for the tower `Tw p k` of the conductor `p`: correctness and the two cost
forms of Theorem 3(a) with the parameter `m`. -/
def AlgHolds15 (Tw : ℕ → ℕ → Tower) (C1 : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop := fun p k _ m =>
  ∀ (x : (Tw p k).Inst (tp p + 1)) (β : ℕ), 1 ≤ β → (Tw p k).Sz (tp p + 1) x ≤ β →
    (Tw p k).Good (tp p + 1) x ((Tw p k).solve (tp p + 1) x).1 ∧
    ((((Tw p k).solve (tp p + 1) x).2 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (4 * (C1 : ℝ) * Real.logb 2 (2 * ((p - 1 : ℕ) : ℝ)) * Real.logb 2 m) *
        ((m : ℝ) * β) ^ (4 * (C1 : ℝ)) ∧
    ((((Tw p k).solve (tp p + 1) x).2 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (2 * (4 * (C1 : ℝ)) * (Real.logb 2 m) ^ 2) * (β : ℝ) ^ (4 * (C1 : ℝ))

/-- **Hypothesis (cited, [1, Theorem A, Proposition 23.5(a), Lemma 23.6] with the changes 1 to 10 of
Theorem 15).** For every prime `p ≥ 5`, rank `k` and `r ≥ P((p-1)/2)`: the base, the rank-two levels (with
`mstar C (p-1) 0 r`) and the outer level (with `mstar C (p-1) k r`) of the tower satisfy their specifications
with the constant `m^C1`. -/
def FamilyPrim (Tw : ℕ → ℕ → Tower) (C : ℝ) (C1 : ℕ) : Prop :=
  ∀ p k r : ℕ, p.Prime → 5 ≤ p → CycD.bigP ((p - 1) / 2) ≤ r →
    BaseSpec (Tw p k) (CycD.mstar C (p - 1) 0 r ^ C1) ∧
    (∀ i < tp p, StepSpec (Tw p k) i (CycD.mstar C (p - 1) 0 r ^ C1) (CycD.mstar C (p - 1) 0 r ^ C1)
      (CycD.mstar C (p - 1) 0 r ^ C1)) ∧
    StepSpec (Tw p k) (tp p) (CycD.mstar C (p - 1) k r ^ C1) (CycD.mstar C (p - 1) k r ^ C1)
      (CycD.mstar C (p - 1) k r ^ C1)

/-- **Theorem 15(a) as an algorithm: the hypothesis `PrimeConductorAlgorithm` of `CycD.theorem15` is derived.**
The chain induction and the cost recurrence turn the specifications of the cited primitives into the
statement `AlgHolds15` for every `r ≥ P((p-1)/2)`. -/
theorem primeConductorAlgorithm_of_family (Tw : ℕ → ℕ → Tower) (C : ℝ) (C1 : ℕ) (hC : 1 ≤ C) (hC1 : 1 ≤ C1)
    (hF : FamilyPrim Tw C C1) : CycD.PrimeConductorAlgorithm (AlgHolds15 Tw C1) C := by
  intro p k r hp h5 hr x β hβ hx
  obtain ⟨hB, hIn, hOut⟩ := hF p k r hp h5 hr
  have hn : 1 ≤ p - 1 := by omega
  have hr1 : 1 ≤ k + r := by have := bigP_pos p h5; omega
  have hm := two_n_le_mstar C hC (p - 1) k r hn hr1
  have hmono := mstar_mono_k C (by linarith) (p - 1) k r hn
  obtain ⟨h1, h2, h3⟩ := alg_outer_inner (Tw p k) (p - 1) (CycD.mstar C (p - 1) k r)
    (CycD.mstar C (p - 1) 0 r) C1 (tp p) hn (two_pow_tp_succ p h5) hm hmono hC1 hB hIn hOut x β hβ hx
  exact ⟨h1, by simpa using h2, h3⟩

/-- **Theorem 15, algorithmic form.** Under the specifications `FamilyPrim` of the cited primitives, for every
prime `p ≥ 5` and rank `k`, with `N = (p-1)/2` and `r = P(N)`: there is a chain `1 = N_0 ∣ ... ∣ N_t = N` with
prime quotients at most `r`; the algorithm (the composition of the levels) outputs the filtration guarantee of
Theorem 3(a) within the stated number of steps, with `m* = mstar C (p-1) k r`; and `ln m*` has the stated form. -/
theorem theorem15_algorithm (Tw : ℕ → ℕ → Tower) (C : ℝ) (C1 : ℕ) (hC : 1 ≤ C) (hC1 : 1 ≤ C1)
    (hF : FamilyPrim Tw C C1) (p k : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    (∃ (t : ℕ) (D : ℕ → ℕ), D 0 = 1 ∧ D t = (p - 1) / 2 ∧
      ∀ i < t, D i ∣ D (i + 1) ∧ (D (i + 1) / D i).Prime ∧ D (i + 1) / D i ≤ CycD.bigP ((p - 1) / 2)) ∧
    CycD.bigP ((p - 1) / 2) ≤ (p - 1) / 2 ∧ (p - 1) / 2 < p ∧
    AlgHolds15 Tw C1 p k (CycD.bigP ((p - 1) / 2)) (CycD.mstar C (p - 1) k (CycD.bigP ((p - 1) / 2))) ∧
    Real.log (CycD.mstar C (p - 1) k (CycD.bigP ((p - 1) / 2)) : ℝ) ≤
      C * ((k : ℝ) + CycD.bigP ((p - 1) / 2)) ^ 2 * Real.log (2 * ((p - 1 : ℕ) : ℝ)) +
        C * ((k : ℝ) + CycD.bigP ((p - 1) / 2)) ^ 4 * Real.log 2 + Real.log 2 :=
  CycD.theorem15 (AlgHolds15 Tw C1) C (by linarith) (primeConductorAlgorithm_of_family Tw C C1 hC hC1 hF) p k hp h5

/-! ### Theorem 18 (filtration transfer) -/

/-- The filtration algorithm for the conductor `p` of Theorem 15 (all ranks `k`). -/
def FiltAlg (Tw : ℕ → ℕ → Tower) (C : ℝ) (C1 : ℕ) : ℕ → Prop := fun p =>
  ∀ k, AlgHolds15 Tw C1 p k (CycD.bigP ((p - 1) / 2)) (CycD.mstar C (p - 1) k (CycD.bigP ((p - 1) / 2)))

/-- **Theorem 18, algorithmic form.** With `Alg := FiltAlg` (now derived from `FamilyPrim`, not assumed), the
transfer hypothesis `FiltrationTransfer` of [Theorems 10 and 11] gives Theorems 10, 11 for the conductor `p`,
together with the constants of `CycD.theorem18`. -/
theorem theorem18_algorithm (Tw : ℕ → ℕ → Tower) (C : ℝ) (C1 : ℕ) (hC : 1 ≤ C) (hC1 : 1 ≤ C1)
    (hF : FamilyPrim Tw C C1) (Thm1011 : ℕ → Prop) (hT : CycD.FiltrationTransfer (FiltAlg Tw C C1) Thm1011)
    (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) :
    FiltAlg Tw C C1 p ∧ Thm1011 p ∧ CycD.tau2 p = (((1 + 1 / (((p - 1 : ℕ)) : ℚ) : ℚ)) : ℝ) ∧
    CycD.nu2 p = NumberField.rootDiscr (CyclotomicField p ℚ) / ((p : ℝ) - 1) ∧
    CycD.tau2 p / CycD.nu2 p = (p : ℝ) ^ (1 / ((p : ℝ) - 1)) ∧ CycD.mu2 p * CycD.tau2 p = 2 := by
  have hA : ∀ q, q.Prime → 5 ≤ q → FiltAlg Tw C C1 q := fun q hq h5q k =>
    primeConductorAlgorithm_of_family Tw C C1 hC hC1 hF q k _ hq h5q le_rfl
  have h18 := CycD.theorem18 (FiltAlg Tw C C1) Thm1011 hT hA p h5
  exact ⟨hA p hp.out h5, h18.1, h18.2.1, h18.2.2.2.2.2.2.1, h18.2.2.2.2.2.2.2.1, h18.2.2.2.2.2.2.2.2⟩

/-! ## F. Theorems 3(b) and 20: list decoding for every `γ > 1` -/

open CycE in
/-- **The radius.** For `γ > 1` rational, `c ≥ 3`, `J = Jleast γ c` and any `ndmin > 0` there is `ρ` with
`ρ² ∈ ℚ`, `ρ ≥ ndmin/γ` and `v_J ν_c^{-1/J} ρ < ndmin`.  (The window is nonempty exactly because
`v_J < γ ν_c^{1/J}`, the definition of `J`.) -/
theorem exists_radius (γ : ℚ) (hγ : 1 < γ) (c : ℕ) (hc : 3 ≤ c) (ndmin : ℝ) (hnd : 0 < ndmin) :
    ∃ ρ : ℝ, 0 < ρ ∧ (∃ q : ℚ, ρ ^ 2 = q) ∧ ndmin / γ ≤ ρ ∧
      vJ (Jleast γ c) / nu c ^ (1 / (Jleast γ c : ℝ)) * ρ < ndmin := by
  obtain ⟨hgood, -⟩ := theorem20_constants γ hγ c hc
  obtain ⟨hJ, hv⟩ := hgood
  set J := Jleast γ c
  have hγR : (1 : ℝ) < γ := by exact_mod_cast hγ
  have hνpos : 0 < nu c := nu_pos c
  have he : 0 < nu c ^ (1 / (J : ℝ)) := Real.rpow_pos_of_pos hνpos _
  have hvpos : 0 < vJ J := vJ_pos hJ
  set e := nu c ^ (1 / (J : ℝ))
  have hab : ndmin / γ < ndmin * e / vJ J := by
    rw [div_lt_div_iff₀ (by linarith) hvpos]
    nlinarith [mul_lt_mul_of_pos_left hv hnd]
  have ha0 : 0 < ndmin / γ := by positivity
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (pow_lt_pow_left₀ hab ha0.le (two_ne_zero))
  have hq0 : (0 : ℝ) < q := lt_trans (by positivity) hq1
  refine ⟨Real.sqrt q, Real.sqrt_pos.2 hq0, ⟨q, Real.sq_sqrt hq0.le⟩, ?_, ?_⟩
  · calc ndmin / γ = Real.sqrt ((ndmin / γ) ^ 2) := (Real.sqrt_sq ha0.le).symm
      _ ≤ Real.sqrt q := Real.sqrt_le_sqrt hq1.le
  · have h1 : Real.sqrt q < ndmin * e / vJ J := by
      rw [Real.sqrt_lt' (by positivity)]; exact hq2
    calc vJ J / e * Real.sqrt q < vJ J / e * (ndmin * e / vJ J) :=
          mul_lt_mul_of_pos_left h1 (by positivity)
      _ = ndmin := by field_simp

/-- Decoder instance (abstract data of the lattice and of the query): radius, `ndmin(Λ)`, the factor
`B = v_J ν_c^{-1/J}`, the true list, `nd` of the sublattices that can be returned (all at least `ndmin`), and
the packing bound for the list (cited, [1, Step 5 of Theorem 11.14 and Lemma 11.12(c)]):
if `B ρ < ndmin` the points of the list have mutual distances larger than `v_J ρ`, hence at most `bd` of them. -/
structure DecInst (X W : Type) where
  rho : ℝ
  ndmin : ℝ
  B : ℝ
  lst : List X
  ndW : W → ℝ
  ndW_ge : ∀ w, ndmin ≤ ndW w
  bd : ℝ
  pack : B * rho < ndmin → (lst.length : ℝ) ≤ bd

/-- Decoder output: the list, or a (nonzero) sublattice. -/
inductive DecOut (X W : Type)
  | list : List X → DecOut X W
  | sub : W → DecOut X W

/-- Output guarantee of the decoder ([1, Corollary 11.15, Theorem 11.14(a)] with `v_J ν_c^{-1/J}`): the list
is the true list, or the returned sublattice has `nd(W) ≤ B ρ`. -/
def DecGood {X W : Type} (I : DecInst X W) : DecOut X W → Prop
  | .list l => l = I.lst
  | .sub w => I.ndW w ≤ I.B * I.rho

/-- **Step 2 of the proof of Theorem 20.** If `B ρ < ndmin(Λ)`, no sublattice is returned: the list is. -/
theorem list_of_good {X W : Type} (I : DecInst X W) (o : DecOut X W) (h : DecGood I o)
    (hB : I.B * I.rho < I.ndmin) : o = .list I.lst ∧ (I.lst.length : ℝ) ≤ I.bd := by
  refine ⟨?_, I.pack hB⟩
  cases o with
  | list l => simpa [DecGood] using h
  | sub w =>
    have h' : I.ndW w ≤ I.B * I.rho := h
    exact absurd (lt_of_le_of_lt (le_trans (I.ndW_ge w) h') hB) (lt_irrefl _)

/-- Own steps plus (number of queries) times a uniform bound for the answers. -/
theorem one_level_cost {Q0 O0 α : Type} (p : Prog Q0 O0 α) (o : Q0 → O0 × ℕ) (q F : ℕ)
    (hq : (p.trace o).qs.length ≤ q) (hF : ∀ y ∈ (p.trace o).qs, (o y).2 ≤ F) :
    (p.trace o).out.2 ≤ (p.trace o).own + q * F := by
  have h1 := Prog.osteps_le o p F hF
  have h2 : (p.trace o).qs.length * F ≤ q * F := Nat.mul_le_mul_right _ hq
  show (p.trace o).own + (p.trace o).osteps ≤ _
  omega

/-- Step 3 of the proof of Theorem 20 (ranks): a sublattice of rank `j ≤ J - 1` over `R_i` has rank at most
`(J-1) r` over `R_{i-1}` when `[R_i : R_{i-1}] ≤ r`; one more for `F ∩ z^{-1}(R_{i-1})`; all query ranks are at
most `k* = max {k+1, (J-1) r + 1}`. -/
theorem query_rank_le (k c J j e : ℕ) (hj : j ≤ J - 1) (he : e ≤ CycE.bigP c) :
    j * e ≤ (J - 1) * CycE.bigP c ∧ j * e + 1 ≤ CycE.kstar k c J ∧ k + 1 ≤ CycE.kstar k c J := by
  have h : j * e ≤ (J - 1) * CycE.bigP c := Nat.mul_le_mul hj he
  refine ⟨h, ?_, le_max_left _ _⟩
  unfold CycE.kstar
  have := le_max_right (k + 1) ((J - 1) * CycE.bigP c + 1)
  omega

theorem two_le_totient (c : ℕ) (hc : 3 ≤ c) : 2 ≤ c.totient := by
  have h1 : 0 < c.totient := Nat.totient_pos.2 (by omega)
  obtain ⟨a, ha⟩ := Nat.totient_even (by omega : 2 < c)
  omega

/-- `J + 1 ≤ 2 k* ≤ ln m*` for `m* = mStar C n k* r` (`n ≥ 2`, `r ≥ 2`, `C ≥ 1`). -/
theorem two_kstar_le_log (C n k r : ℕ) (hC : 1 ≤ C) (hn : 2 ≤ n) (hr : 2 ≤ r) :
    2 * (k : ℝ) ≤ Real.log (CycB.mStar C n k r) := by
  refine le_trans ?_ (CycB.log_mStar_ge C n k r (by omega))
  have hl : 1 ≤ Real.log (2 * n) := by
    have h4 : (4 : ℝ) ≤ 2 * n := by exact_mod_cast (by omega : 4 ≤ 2 * n)
    have : Real.log 4 ≤ Real.log (2 * n) := Real.log_le_log (by norm_num) h4
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  have hC' : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h1 : 2 * (k : ℝ) ≤ ((k : ℝ) + r) ^ 2 := by nlinarith
  have h2 : ((k : ℝ) + r) ^ 2 ≤ C * ((k : ℝ) + r) ^ 2 := by nlinarith [sq_nonneg ((k : ℝ) + r)]
  have h3 : C * ((k : ℝ) + r) ^ 2 ≤ C * ((k : ℝ) + r) ^ 2 * Real.log (2 * n) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ C) (sq_nonneg ((k : ℝ) + r))]
  linarith

/-- **Theorem 20, algorithmic statement.**  Let `c ≥ 3`, `γ > 1` rational, `J = Jleast γ c`, `B = v_J ν_c^{-1/J}`.
The decoder program `P` (the construction on the chain, one query per level of the chain to the algorithm of
Theorem 3, hypothesis `hP` = [1, Theorem 11.14, Corollary 11.15] with the steps 1 to 3 of the proof) is run
against the oracle `o` (the filtration algorithm of Theorem 3 for the queried ranks, correct answers of cost at
most `F` on the queried sizes).  Then there is a radius `ρ` with `ρ² ∈ ℚ`, `ρ ≥ ndmin(Λ)/γ`, `B ρ < ndmin(Λ)`, and
for every decoder instance of this radius the output is the list, of at most `(1 + 2/v_J)^(J-1)` elements, using
at most `b + q F` steps; moreover the constants of `CycE.theorem20_constants` hold. -/
theorem theorem20_algorithm {X W Q0 O0 : Type} (good0 : Q0 → O0 → Prop) (sz0 : Q0 → ℕ)
    (P : DecInst X W → Prog Q0 O0 (DecOut X W)) (q g b F : ℕ) (γ : ℚ) (hγ : 1 < γ) (c : ℕ) (hc : 3 ≤ c)
    (hP : ∀ (I : DecInst X W) (o : Q0 → O0 × ℕ), (∀ y, good0 y (o y).1) →
      DecGood I ((P I).trace o).res ∧ ((P I).trace o).qs.length ≤ q ∧ ((P I).trace o).own ≤ b ∧
        ∀ y ∈ ((P I).trace o).qs, sz0 y ≤ g)
    (o : Q0 → O0 × ℕ) (ho : ∀ y, good0 y (o y).1) (hF : ∀ y, sz0 y ≤ g → (o y).2 ≤ F)
    (ndmin : ℝ) (hnd : 0 < ndmin) :
    (∃ ρ : ℝ, 0 < ρ ∧ (∃ r : ℚ, ρ ^ 2 = r) ∧ ndmin / γ ≤ ρ ∧
      CycE.vJ (CycE.Jleast γ c) / CycE.nu c ^ (1 / (CycE.Jleast γ c : ℝ)) * ρ < ndmin ∧
      ∀ I : DecInst X W, I.rho = ρ → I.ndmin = ndmin →
        I.B = CycE.vJ (CycE.Jleast γ c) / CycE.nu c ^ (1 / (CycE.Jleast γ c : ℝ)) →
        ((P I).trace o).res = .list I.lst ∧ (I.lst.length : ℝ) ≤ I.bd ∧
        ((P I).trace o).out.2 ≤ b + q * F) ∧
    (CycE.Good (γ : ℝ) c (CycE.Jleast γ c)
      ∧ (∀ J, CycE.Good (γ : ℝ) c J → CycE.Jleast γ c ≤ J)
      ∧ CycE.Jleast γ c ≤ max (CycE.J1 (Real.sqrt γ)) ⌈2 * Real.log (1 / CycE.nu c) / Real.log γ⌉₊
      ∧ Real.log (1 / CycE.nu c) ≤ 0.112 * (c.primeFactors.card : ℝ)
      ∧ (2 < (γ : ℝ) * CycE.nu c → CycE.Jleast γ c = 1 ∧ CycE.listBound γ c = 1)
      ∧ (∀ k, CycE.Jleast γ c + 1 ≤ 2 * CycE.kstar k c (CycE.Jleast γ c))) := by
  refine ⟨?_, CycE.theorem20_constants γ hγ c hc⟩
  obtain ⟨ρ, h0, hq, hlo, hhi⟩ := exists_radius γ hγ c hc ndmin hnd
  refine ⟨ρ, h0, hq, hlo, hhi, fun I hρ hnd' hB => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hP I o ho
  have hlt : I.B * I.rho < I.ndmin := by rw [hρ, hnd', hB]; exact hhi
  obtain ⟨hl, hlen⟩ := list_of_good I _ h1 hlt
  exact ⟨hl, hlen, (one_level_cost (P I) o q F h2 fun y hy => hF y (h4 y hy)).trans
    (Nat.add_le_add_right h3 _)⟩

/-- **Theorem 3(b), part (a) of [1, Theorem B] for `γ ν_c > 2`.** Here `J = 1`, `B = 2/ν_c`, the radius satisfies
`2ρ/ν_c < ndmin`, and the list has at most one element. -/
theorem theorem3b_radius (γ : ℚ) (hγ : 1 < γ) (c : ℕ) (hc : 3 ≤ c) (h2 : 2 < (γ : ℝ) * CycE.nu c)
    (ndmin : ℝ) (hnd : 0 < ndmin) :
    ∃ ρ : ℝ, 0 < ρ ∧ (∃ r : ℚ, ρ ^ 2 = r) ∧ ndmin / γ ≤ ρ ∧ 2 / CycE.nu c * ρ < ndmin := by
  obtain ⟨ρ, h0, hq, hlo, hhi⟩ := exists_radius γ hγ c hc ndmin hnd
  have hJ := (CycE.theorem20_constants γ hγ c hc).2.2.2.2.1 h2
  rw [hJ.1, CycE.vJ_one] at hhi
  simp only [Nat.cast_one, div_one, Real.rpow_one] at hhi
  exact ⟨ρ, h0, hq, hlo, hhi⟩

/-- **Computing `J` by rational comparisons** (proof of Theorem 20, last paragraph): for `n ≥ 1`,
`v_J < γ ν_c^{1/J}` holds iff `((J+1)^(J+1)/J^J)^n < γ^(2Jn) (ν_c²)^n`, a comparison of rational numbers when
`γ ∈ ℚ` and `(ν_c²)^n = |Δ_K|/n^n` is rational. -/
theorem good_iff_rational (γ : ℚ) (hγ : 1 < γ) (c n J : ℕ) (hn : 1 ≤ n) :
    CycE.Good (γ : ℝ) c J ↔
      1 ≤ J ∧ (((J : ℝ) + 1) ^ (J + 1) / (J : ℝ) ^ J) ^ n < (γ : ℝ) ^ (2 * J * n) * (CycE.nuSq c) ^ n := by
  have hγR : (1 : ℝ) < γ := by exact_mod_cast hγ
  unfold CycE.Good
  refine and_congr_right fun hJ => ?_
  have hνpos : 0 < CycE.nu c := CycE.nu_pos c
  have he : 0 < CycE.nu c ^ (1 / (J : ℝ)) := Real.rpow_pos_of_pos hνpos _
  have hx : 0 < CycE.vJ J := CycE.vJ_pos hJ
  have hN : 2 * J * n ≠ 0 := by positivity
  rw [← pow_lt_pow_iff_left₀ hx.le (by positivity : 0 ≤ (γ : ℝ) * CycE.nu c ^ (1 / (J : ℝ))) hN]
  have hJ0 : (J : ℝ) ≠ 0 := by positivity
  have e1 : CycE.vJ J ^ (2 * J * n) = (((J : ℝ) + 1) ^ (J + 1) / (J : ℝ) ^ J) ^ n := by
    rw [pow_mul, CycE.vJ_pow hJ]
  have e2 : ((γ : ℝ) * CycE.nu c ^ (1 / (J : ℝ))) ^ (2 * J * n) = (γ : ℝ) ^ (2 * J * n) * (CycE.nuSq c) ^ n := by
    rw [mul_pow]
    congr 1
    have h1 : (CycE.nu c ^ (1 / (J : ℝ))) ^ J = CycE.nu c := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hνpos.le]
      field_simp
      simp
    have h2 : (CycE.nu c ^ (1 / (J : ℝ))) ^ (2 * J * n) = (CycE.nu c ^ 2) ^ n := by
      rw [show 2 * J * n = J * (2 * n) by ring, pow_mul, h1, pow_mul]
    rw [h2]
    unfold CycE.nu
    rw [Real.sq_sqrt (CycE.nuSq_pos c).le]
  rw [e1, e2]

/-! ## G. Non-vacuity (content) lemmas -/

/-- The identity tower: every level returns its input after one query to the level below. -/
abbrev idTower : Tower where
  Inst := fun _ => ℕ
  Out := fun _ => ℕ
  Good := fun _ x y => y = x
  Sz := fun _ x => x
  base := fun x => (x, 0)
  step := fun _ x => Prog.query x (fun y => Prog.ret y)

theorem idTower_base : BaseSpec idTower 1 := fun x => ⟨rfl, by simp [idTower]⟩

theorem idTower_step (i : ℕ) : StepSpec idTower i 1 1 1 := by
  intro x o ho
  have h := ho x
  simp only [idTower, Prog.trace] at h ⊢
  refine ⟨h, by simp, by simp, ?_⟩
  intro y hy
  simp at hy
  subst hy
  simp

/-- A tower whose base algorithm is wrong (it adds one). -/
abbrev badBase : Tower := { idTower with base := fun x => (x + 1, 0) }

/-- A tower whose step algorithm is wrong (it adds one to the oracle answer). -/
abbrev badStep : Tower := { idTower with step := fun _ x => Prog.query x (fun y => Prog.ret (y + 1)) }

theorem content_chain_induction :
    -- the hypotheses `BaseSpec`, `StepSpec` are satisfiable and give the conclusion of `solve_good_cost`
    (BaseSpec idTower 1 ∧ ∀ i, StepSpec idTower i 1 1 1 ∧
      ∀ x : ℕ, idTower.Good i x (idTower.solve i x).1) ∧
    -- without the base specification the conclusion fails (one level)
    ((∀ i, StepSpec badBase i 1 1 1) ∧ ¬ BaseSpec badBase 1 ∧ ¬ badBase.Good 1 0 (badBase.solve 1 0).1) ∧
    -- without the step specification the conclusion fails
    (BaseSpec badStep 1 ∧ ¬ StepSpec badStep 0 1 1 1 ∧ ¬ badStep.Good 1 0 (badStep.solve 1 0).1) := by
  refine ⟨⟨idTower_base, fun i => ⟨idTower_step i, fun x => ?_⟩⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact (solve_good_cost idTower 1 i le_rfl idTower_base (fun j _ => idTower_step j) i le_rfl x _ le_rfl).1
  · intro i x o ho
    have h := ho x
    simp only [badBase, idTower, Prog.trace] at h ⊢
    refine ⟨h, by simp, by simp, ?_⟩
    intro y hy
    simp at hy
    subst hy
    simp
  · intro h
    have := (h 0).1
    simp [badBase, idTower] at this
  · intro h
    simp [badBase, idTower, Tower.solve, Trace.out, Prog.trace] at h
  · intro x
    refine ⟨rfl, ?_⟩
    simp [badStep, idTower]
  · intro h
    have := (h 0 (fun y => (y, 0)) (fun _ => rfl)).1
    simp [badStep, idTower, Prog.trace] at this
  · intro h
    simp [badStep, idTower, Tower.solve, Trace.out, Prog.trace] at h

/-- Non-vacuity of the generic algorithmic statement (and of Theorems 3(a), 15(a)): the identity tower with
one level, `n = 1`, `m = 2`, `C1 = 1` satisfies all hypotheses, and the conclusion is nontrivial. -/
theorem content_alg_generic (x β : ℕ) (hx : x ≤ β) :
    idTower.Good 1 x (idTower.solve 1 x).1 ∧
      (((idTower.solve 1 x).2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (4 * ((1 : ℕ) : ℝ) * Real.logb 2 (2 * ((1 : ℕ) : ℝ)) *
        Real.logb 2 ((2 : ℕ) : ℝ)) * β := by
  refine alg_generic idTower 1 2 1 1 le_rfl (by norm_num) (by norm_num) le_rfl ?_ ?_ x β hx
  · simpa using idTower_base.mono (by norm_num : 1 ≤ 2 ^ 1)
  · intro i _
    simpa using (idTower_step i).mono (by norm_num : 1 ≤ 2 ^ 1) (by norm_num) (by norm_num)

/-- Non-vacuity of Theorem 3(a): for `c = 3` (`n = 2`, `r = 3`) with the one-level chain `D = 1`. -/
theorem content_theorem3 (x β : ℕ) (hx : x ≤ β) (hβ : 1 ≤ β) :
    idTower.Good 1 x (idTower.solve 1 x).1 ∧
    (((idTower.solve 1 x).2 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (2 * (4 * ((1 : ℕ) : ℝ)) * (Real.logb 2 (CycB.mStar 1 1 1 3)) ^ 2) * (β : ℝ) ^ (4 * ((1 : ℕ) : ℝ)) := by
  have h0 := CycB.mStar_pos 1 1 0 3 le_rfl
  have h1 := CycB.mStar_pos 1 1 1 3 le_rfl
  have hB : BaseSpec idTower (CycB.mStar 1 1 0 3 ^ 1) := by
    simpa using idTower_base.mono h0
  have hOut : StepSpec idTower 0 (CycB.mStar 1 1 1 3 ^ 1) (CycB.mStar 1 1 1 3 ^ 1) (CycB.mStar 1 1 1 3 ^ 1) := by
    simpa using (idTower_step 0).mono h1 h1 h1
  have := theorem3_algorithm idTower 1 1 1 3 0 (fun _ => 1) (by norm_num) le_rfl le_rfl 1 le_rfl
    ⟨le_rfl, fun i hi => absurd hi (by omega)⟩ rfl hB (fun i hi => absurd hi (by omega)) hOut x β hβ hx
  exact ⟨this.1, this.2.2⟩

/-- Non-vacuity of `FamilyPrim` and of Theorems 15, 18 (algorithmic forms): the identity tower family satisfies
the specification for every prime and `r ≥ P((p-1)/2)`, and a family with a wrong base does not. -/
theorem content_familyPrim (C : ℝ) (hC : 1 ≤ C) :
    FamilyPrim (fun _ _ => idTower) C 1 ∧ ¬ FamilyPrim (fun _ _ => badBase) C 1 := by
  have hpos : ∀ n k r : ℕ, 1 ≤ n → 1 ≤ CycD.mstar C n k r := fun n k r hn => by
    unfold CycD.mstar
    exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith [CycD.one_le_mstarReal C (by linarith) n k r hn])).ne'
  constructor
  · intro p k r hp h5 hr
    have hn : 1 ≤ p - 1 := by omega
    refine ⟨?_, fun i _ => ?_, ?_⟩
    · simpa using idTower_base.mono (hpos (p - 1) 0 r hn)
    · simpa using (idTower_step i).mono (hpos (p - 1) 0 r hn) (hpos (p - 1) 0 r hn) (hpos (p - 1) 0 r hn)
    · simpa using (idTower_step (tp p)).mono (hpos (p - 1) k r hn) (hpos (p - 1) k r hn) (hpos (p - 1) k r hn)
  · intro h
    have := (h 5 0 2 (by norm_num) le_rfl (by decide +kernel)).1 0
    simp [badBase, idTower] at this

/-- Non-vacuity of Theorem 20: the decoder hypotheses are satisfiable (a decoder that returns the true list),
the radius of the theorem exists for `c = 9`, `γ = 3/2` (where `J = 3`), and the conclusion `list` fails when the
condition `B ρ < ndmin` is dropped (a returned sublattice of `nd = ndmin = B ρ`). -/
theorem content_theorem20 :
    (∃ ρ : ℝ, 0 < ρ ∧ (∃ r : ℚ, ρ ^ 2 = r) ∧ 1 / ((3 / 2 : ℚ) : ℝ) ≤ ρ ∧
      CycE.vJ (CycE.Jleast (3 / 2 : ℚ) 9) / CycE.nu 9 ^ (1 / (CycE.Jleast (3 / 2 : ℚ) 9 : ℝ)) * ρ < 1) ∧
    (∃ (I : DecInst Unit Unit) (o : DecOut Unit Unit), DecGood I o ∧ I.B * I.rho = I.ndmin ∧ o ≠ .list I.lst) ∧
    (∀ (I : DecInst Unit Unit), DecGood I (.list I.lst)) := by
  refine ⟨exists_radius (3 / 2) (by norm_num) 9 (by norm_num) 1 one_pos, ?_, fun I => rfl⟩
  refine ⟨⟨1, 1, 1, [], fun _ => 1, fun _ => le_rfl, 0, fun h => absurd h (by norm_num)⟩, .sub (), ?_, by norm_num, by simp⟩
  simp [DecGood]

/-- `tp 5 = 1`: the conductor `5` has a chain of one prime step. -/
theorem tp_five : tp 5 = 1 := by decide +kernel

/-- The tower with a wrong base algorithm outputs `x + 1` at every level. -/
theorem badBase_solve_fst (i x : ℕ) : (badBase.solve i x).1 = x + 1 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [Tower.solve, Trace.out, Prog.trace, badBase, idTower, ih] at *

/-- Non-vacuity of Theorem 15 (algorithmic form), through `theorem15_algorithm` itself: the identity tower family
satisfies `FamilyPrim`, hence the conclusion `AlgHolds15` of the theorem holds for `p = 5`, `k = 1`; and for a
family whose base algorithm is wrong the conclusion fails. -/
theorem content_theorem15 :
    AlgHolds15 (fun _ _ => idTower) 1 5 1 (CycD.bigP ((5 - 1) / 2)) (CycD.mstar 1 (5 - 1) 1 (CycD.bigP ((5 - 1) / 2))) ∧
    ¬ AlgHolds15 (fun _ _ => badBase) 1 5 1 (CycD.bigP ((5 - 1) / 2)) (CycD.mstar 1 (5 - 1) 1 (CycD.bigP ((5 - 1) / 2))) := by
  refine ⟨(theorem15_algorithm (fun _ _ => idTower) 1 1 le_rfl le_rfl (content_familyPrim 1 le_rfl).1 5 1
    (by norm_num) le_rfl).2.2.2.1, ?_⟩
  intro h
  have := (h (0 : ℕ) 1 le_rfl (by simp [idTower])).1
  have h2 := badBase_solve_fst (tp 5 + 1) 0
  simp only [badBase, idTower] at this h2
  omega

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- Non-vacuity of Theorem 18 (algorithmic form), through `theorem18_algorithm` itself: with the identity tower
family and `Thm1011 := FiltAlg` (so that `FiltrationTransfer` holds), the conclusion for `p = 5` holds, including
the constants `μ² τ² = 2`; for a family whose base algorithm is wrong, `FiltAlg` fails. -/
theorem content_theorem18 :
    (FiltAlg (fun _ _ => idTower) 1 1 5 ∧ CycD.mu2 5 * CycD.tau2 5 = 2) ∧
    ¬ FiltAlg (fun _ _ => badBase) 1 1 5 := by
  refine ⟨?_, ?_⟩
  · have h := theorem18_algorithm (fun _ _ => idTower) 1 1 le_rfl le_rfl (content_familyPrim 1 le_rfl).1
      (FiltAlg (fun _ _ => idTower) 1 1) (fun _ h => h) 5 (by norm_num)
    exact ⟨h.1, h.2.2.2.2.2⟩
  · intro h
    have := (h 0 (0 : ℕ) 1 le_rfl (by simp [idTower])).1
    have h2 := badBase_solve_fst (tp 5 + 1) 0
    simp only [badBase, idTower] at this h2
    omega

/-- The decoder program of the instance of Theorem 20 below: it returns the true list without any query. -/
def retProg (I : DecInst Unit Unit) : Prog Unit Unit (DecOut Unit Unit) := .ret (.list I.lst)

/-- Non-vacuity of Theorem 20 (algorithmic statement), through `theorem20_algorithm` itself: with the decoder
program `retProg` (no queries, no steps; its guarantee `hP` holds for every oracle), `c = 9`, `γ = 3/2`,
`ndmin = 1`, the radius exists and every decoder instance of that radius returns the list, within the stated
number of steps. -/
theorem content_theorem20_alg :
    ∃ ρ : ℝ, 0 < ρ ∧ (∃ r : ℚ, ρ ^ 2 = r) ∧ 1 / ((3 / 2 : ℚ) : ℝ) ≤ ρ ∧
      CycE.vJ (CycE.Jleast (3 / 2 : ℚ) 9) / CycE.nu 9 ^ (1 / (CycE.Jleast (3 / 2 : ℚ) 9 : ℝ)) * ρ < 1 ∧
      ∀ I : DecInst Unit Unit, I.rho = ρ → I.ndmin = 1 →
        I.B = CycE.vJ (CycE.Jleast (3 / 2 : ℚ) 9) / CycE.nu 9 ^ (1 / (CycE.Jleast (3 / 2 : ℚ) 9 : ℝ)) →
        ((retProg I).trace (fun _ => ((), 0))).res = .list I.lst ∧ (I.lst.length : ℝ) ≤ I.bd ∧
          ((retProg I).trace (fun _ => ((), 0))).out.2 ≤ 0 + 0 * 0 :=
  (theorem20_algorithm (X := Unit) (W := Unit) (fun _ _ => True) (fun _ => 0) retProg 0 0 0 0 (3 / 2) (by norm_num)
    9 (by norm_num) (fun I o _ => ⟨rfl, by simp [retProg, Prog.trace], by simp [retProg, Prog.trace],
      by simp [retProg, Prog.trace]⟩) (fun _ => ((), 0)) (fun _ => trivial) (fun _ _ => le_rfl) 1 one_pos).1

end CycG

#print axioms CycG.solve_good_cost
#print axioms CycG.solve_cost_pow
#print axioms CycG.alg_generic
#print axioms CycG.isChain_degChain
#print axioms CycG.exists_degChain_smooth
#print axioms CycG.exists_degChain_prime
#print axioms CycG.cost_forms
#print axioms CycG.theorem3_algorithm
#print axioms CycG.alg_outer_inner
#print axioms CycG.primeConductorAlgorithm_of_family
#print axioms CycG.theorem15_algorithm
#print axioms CycG.theorem18_algorithm
#print axioms CycG.exists_radius
#print axioms CycG.list_of_good
#print axioms CycG.one_level_cost
#print axioms CycG.query_rank_le
#print axioms CycG.two_kstar_le_log
#print axioms CycG.theorem20_algorithm
#print axioms CycG.theorem3b_radius
#print axioms CycG.good_iff_rational
#print axioms CycG.content_chain_induction
#print axioms CycG.content_alg_generic
#print axioms CycG.content_theorem3
#print axioms CycG.content_familyPrim
#print axioms CycG.content_theorem20
#print axioms CycG.content_theorem15
#print axioms CycG.content_theorem18
#print axioms CycG.content_theorem20_alg
