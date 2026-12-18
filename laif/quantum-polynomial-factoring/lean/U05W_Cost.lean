import U05W_Levels

/-!
# Cost model with named primitive costs

Lean: cost model with named primitive costs. The primitives are the following named hypotheses, each a `Prop`
taken as an argument and never an axiom.

* `RingOpCost`: one ring operation in `F_q[X]/h` costs `Õ(deg h) log q`.
* `OpCount`: the interval product of the pair polynomials uses `Õ(|S| + |T|)` ring operations
  (the evaluation steps of the interval product, with the number `c + c'` of progressions as a factor).
* `Prop2Cost`: the interval product costs the number of ring operations times the cost of one operation.
* `Prop3Cost`: the distinct degree factorization of `gcd(h, g_i)` costs `Õ(deg h · log(magnitude))`.
* `ModCompCost`: one modular composition modulo a polynomial of degree `d` costs `Õ(d) poly(log q)`.
* `PowerCost`: the power `X^q mod f` costs `Õ(deg f) poly(log q)`.
* `Lemma42Cost`: the powers `X^{q^u} mod f`, `u ∈ S ∪ T`, are computed by `compCount S + compCount T`
  modular compositions and one power computation.
-/

namespace U05W

/-- The polylogarithmic size factor `⌊log₂ n⌋ + 2`. -/
noncomputable def PL (n : ℕ) : ℝ := (Nat.log 2 n : ℝ) + 2

theorem one_le_PL (n : ℕ) : 1 ≤ PL n := by
  unfold PL
  have : (0:ℝ) ≤ Nat.log 2 n := by positivity
  linarith

/-- Cost of a node: an interval product for an inner node, a distinct degree factorization for a leaf. -/
def nodeCost (c2 c3 : ℕ → ℝ) (x : Node) : ℝ := if x.a + 2 ≤ x.b then c2 x.d else c3 x.d

/-- Cost of one level. -/
def levelCost (c2 c3 : ℕ → ℝ) (l : List Node) : ℝ := (l.map (nodeCost c2 c3)).sum

/-- Cost of the whole recursion: the levels `0, ..., ⌈log₂ k⌉`. -/
def totalCost (c2 c3 : ℕ → ℝ) (s : ℕ → Node → ℕ) (d0 k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (Nat.clog 2 k + 1), levelCost c2 c3 (level s d0 k i)

/-- The levels beyond the depth bound are empty, so the sum over any larger range is the same. -/
theorem totalCost_stable (c2 c3 : ℕ → ℝ) (s : ℕ → Node → ℕ) (d0 k D : ℕ) (hD : Nat.clog 2 k + 1 ≤ D) :
    ∑ i ∈ Finset.range D, levelCost c2 c3 (level s d0 k i) = totalCost c2 c3 s d0 k := by
  unfold totalCost
  symm
  apply Finset.sum_subset (Finset.range_subset_range.2 hD)
  intro i hi hi'
  have : Nat.clog 2 k + 1 ≤ i := by simpa using hi'
  simp [level_eq_nil s d0 k i this, levelCost]

/-- Ring operation in `F_q[X]/h` of degree `d`: cost `Õ(d) log q` (source: [2, Theorem 4.4] via [3]). -/
def RingOpCost (ring : ℕ → ℝ) (Cr : ℝ) (e n : ℕ) (L : ℝ) : Prop :=
  ∀ d : ℕ, 0 ≤ ring d ∧ ring d ≤ Cr * d * PL n ^ e * L ^ e

/-- Number of ring operations of one interval product (source: [2, Lemma 4.3], [2, Theorem 4.4]). -/
def OpCount (ops Co : ℝ) (e n : ℕ) (c c' sS sT : ℝ) : Prop :=
  0 ≤ ops ∧ ops ≤ Co * (c + c') * (sS + sT) * PL n ^ e

/-- Interval product, Property 2 of [2, Theorem 2.1]: ring operation count times the cost of one operation
([2, Theorem 4.4]). -/
def Prop2Cost (c2 ring : ℕ → ℝ) (ops : ℝ) : Prop := ∀ d : ℕ, c2 d ≤ ops * ring d

/-- Distinct degree factorization of `gcd(h, g_i)`, `lm` the logarithm of the magnitude of the elements
(source: [2, Theorem 4.8]). -/
def Prop3Cost (c3 : ℕ → ℝ) (C3 : ℝ) (e n : ℕ) (L lm : ℝ) : Prop :=
  ∀ d : ℕ, c3 d ≤ C3 * (lm + 1) * d * PL n ^ e * L ^ e

theorem nodeCost_le (c2 c3 ring : ℕ → ℝ) {ops Co Cr C3 L lm c c' sS sT : ℝ} {e n : ℕ}
    (hr : RingOpCost ring Cr e n L) (ho : OpCount ops Co e n c c' sS sT)
    (h2 : Prop2Cost c2 ring ops) (h3 : Prop3Cost c3 C3 e n L lm)
    (hCr : 0 ≤ Cr) (hCo : 0 ≤ Co) (hC3 : 0 ≤ C3) (hL : 0 ≤ L) (hlm : 0 ≤ lm) (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (hS : 0 ≤ sS) (hT : 0 ≤ sT) (x : Node) :
    nodeCost c2 c3 x ≤
      (Co * (c + c') * (sS + sT) * PL n ^ e * (Cr * PL n ^ e * L ^ e) +
        C3 * (lm + 1) * PL n ^ e * L ^ e) * x.d := by
  have hpl : 0 ≤ PL n := (zero_lt_one.trans_le (one_le_PL n)).le
  have hA : 0 ≤ Co * (c + c') * (sS + sT) * PL n ^ e * (Cr * PL n ^ e * L ^ e) := by positivity
  have hB : 0 ≤ C3 * (lm + 1) * PL n ^ e * L ^ e := by positivity
  have hx : (0 : ℝ) ≤ x.d := Nat.cast_nonneg _
  unfold nodeCost
  split_ifs
  · have h1 : c2 x.d ≤ ops * (Cr * x.d * PL n ^ e * L ^ e) :=
      (h2 x.d).trans (mul_le_mul_of_nonneg_left (hr x.d).2 ho.1)
    have h4 : ops * (Cr * x.d * PL n ^ e * L ^ e) ≤
        Co * (c + c') * (sS + sT) * PL n ^ e * (Cr * PL n ^ e * L ^ e) * x.d := by
      have : ops * (Cr * x.d * PL n ^ e * L ^ e) = ops * (Cr * PL n ^ e * L ^ e) * x.d := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ho.2 (by positivity)) hx
    nlinarith
  · have := h3 x.d
    have h5 : C3 * (lm + 1) * x.d * PL n ^ e * L ^ e = C3 * (lm + 1) * PL n ^ e * L ^ e * x.d := by ring
    nlinarith

theorem levelCost_le (c2 c3 : ℕ → ℝ) (W : ℝ) (hW : 0 ≤ W) (hx : ∀ x : Node, nodeCost c2 c3 x ≤ W * x.d)
    (l : List Node) : levelCost c2 c3 l ≤ W * degSum l := by
  induction l with
  | nil => simp [levelCost, degSum]
  | cons x l ih =>
    have : levelCost c2 c3 (x :: l) = nodeCost c2 c3 x + levelCost c2 c3 l := by simp [levelCost]
    have h2 : degSum (x :: l) = x.d + degSum l := by simp [degSum]
    rw [this, h2]; push_cast
    nlinarith [hx x]

/-- Abstract accounting: with a per-degree cost `W` for a node, the total cost of the recursion is at most
`(⌈log₂ k⌉ + 1) · d0 · W`. -/
theorem totalCost_le (c2 c3 : ℕ → ℝ) (W : ℝ) (hW : 0 ≤ W) (hx : ∀ x : Node, nodeCost c2 c3 x ≤ W * x.d)
    (s : ℕ → Node → ℕ) (d0 k : ℕ) :
    totalCost c2 c3 s d0 k ≤ (Nat.clog 2 k + 1 : ℕ) * (d0 * W) := by
  unfold totalCost
  have : ∀ i ∈ Finset.range (Nat.clog 2 k + 1), levelCost c2 c3 (level s d0 k i) ≤ d0 * W := by
    intro i _
    refine (levelCost_le c2 c3 W hW hx _).trans ?_
    have := degSum_level_le s d0 k i
    have h : (degSum (level s d0 k i) : ℝ) ≤ d0 := by exact_mod_cast this
    nlinarith
  refine (Finset.sum_le_sum this).trans ?_
  simp

/-! ### Preparatory step -/

/-- Number of modular compositions for a sum of progressions `a + j b`, `0 ≤ j ≤ d`, given as triples
`(a, b, d)`: `Σ (⌈log a⌉ + ⌈log b⌉ + d + 1) + Π (d + 1)`. -/
def compCount (P : List (ℕ × ℕ × ℕ)) : ℕ :=
  (P.map fun p => Nat.clog 2 p.1 + Nat.clog 2 p.2.1 + p.2.2 + 1).sum + (P.map fun p => p.2.2 + 1).prod

/-- Size of the sum of progressions. -/
def setSize (P : List (ℕ × ℕ × ℕ)) : ℕ := (P.map fun p => p.2.2 + 1).prod

/-- The modular compositions of the preparatory step and one power computation (source: [2, Lemma 4.2]). -/
def Lemma42Cost (prep cm cf : ℝ) (S T : List (ℕ × ℕ × ℕ)) : Prop :=
  prep ≤ (compCount S + compCount T : ℕ) * cm + cf

/-- Modular composition modulo a polynomial of degree `d` (source: [2, Proposition 1.2]). -/
def ModCompCost (cm Cm : ℝ) (e n d : ℕ) (L : ℝ) : Prop :=
  0 ≤ cm ∧ cm ≤ Cm * d * PL n ^ e * L ^ e

/-- The power `X^q mod f` by repeated squaring (source: [2, Lemma 4.2]). -/
def PowerCost (cf Cf : ℝ) (e d : ℕ) (L : ℝ) : Prop := 0 ≤ cf ∧ cf ≤ Cf * d * L ^ e

theorem clog_le_of_le_exp {a : ℕ} {M : ℝ} (hM : 0 ≤ M) (h : (a : ℝ) ≤ Real.exp M) :
    (Nat.clog 2 a : ℝ) ≤ 2 * M + 1 := by
  by_cases ha : a ≤ 1
  · have : Nat.clog 2 a = 0 := Nat.clog_of_right_le_one ha 2
    simp [this]; linarith
  · push_neg at ha
    have h1 : 2 ^ (Nat.clog 2 a - 1) < a := Nat.pow_pred_clog_lt_self (by norm_num) ha
    have h2 : ((Nat.clog 2 a - 1 : ℕ) : ℝ) * Real.log 2 < Real.log a := by
      have : ((2 ^ (Nat.clog 2 a - 1) : ℕ) : ℝ) < a := by exact_mod_cast h1
      have h3 := Real.log_lt_log (by positivity) this
      simpa [Real.log_pow] using h3
    have h4 : Real.log a ≤ M := by
      have := Real.log_le_log (by positivity : (0:ℝ) < a) h
      simpa using this
    have h5 : (1:ℝ)/2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hpos : 1 ≤ Nat.clog 2 a := by
      exact Nat.clog_pos (by norm_num) ha
    have h6 : (Nat.clog 2 a : ℝ) = ((Nat.clog 2 a - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hpos]; simp
    have h7 : (0:ℝ) ≤ ((Nat.clog 2 a - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith

theorem sum_add_one_le_prod (l : List ℕ) : l.sum + 1 ≤ (l.map (· + 1)).prod := by
  induction l with
  | nil => simp
  | cons d l ih =>
    simp only [List.sum_cons, List.map_cons, List.prod_cons]
    have hp : 1 ≤ (List.map (fun x => x + 1) l).prod := by omega
    nlinarith [Nat.mul_le_mul_left d hp]

theorem compCount_le (P : List (ℕ × ℕ × ℕ)) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ p ∈ P, (p.1 : ℝ) ≤ Real.exp M ∧ (p.2.1 : ℝ) ≤ Real.exp M) :
    (compCount P : ℝ) ≤ P.length * (4 * M + 3) + 2 * setSize P := by
  have key : ∀ Q : List (ℕ × ℕ × ℕ), (∀ p ∈ Q, (p.1 : ℝ) ≤ Real.exp M ∧ (p.2.1 : ℝ) ≤ Real.exp M) →
      (((Q.map fun p => Nat.clog 2 p.1 + Nat.clog 2 p.2.1 + p.2.2 + 1).sum : ℕ) : ℝ) ≤
        Q.length * (4 * M + 3) + (Q.map fun p => p.2.2).sum := by
    intro Q
    induction Q with
    | nil => intro _; simp
    | cons p Q ih =>
      intro hq
      have h1 := clog_le_of_le_exp hM (hq p (by simp)).1
      have h2 := clog_le_of_le_exp hM (hq p (by simp)).2
      have h3 := ih (fun q hq' => hq q (by simp [hq']))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      push_cast at h3 ⊢
      linarith
  have h1 := key P h
  have h2 : (((P.map fun p => p.2.2).sum : ℕ) : ℝ) + 1 ≤ (setSize P : ℕ) := by
    have := sum_add_one_le_prod (P.map fun p => p.2.2)
    simp only [List.map_map] at this
    have h' : ((P.map fun p => p.2.2).sum + 1 : ℕ) ≤ setSize P := by
      unfold setSize; simpa [Function.comp_def] using this
    exact_mod_cast h'
  have hc : compCount P = (P.map fun p => Nat.clog 2 p.1 + Nat.clog 2 p.2.1 + p.2.2 + 1).sum + setSize P := rfl
  rw [hc, Nat.cast_add]
  linarith

end U05W
