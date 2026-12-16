import Mathlib
import ShorB
/-! Corollaries 2 and 3: reversible circuits and factoring gate counts

Scope: cost arithmetic only.  The multiplier bound of Theorem 1 (hypothesis `Thm1Cost`), the Bennett
reversible simulation [6], the modular multiplication reduction, and the circuit-size formulas of
[5] and [3, equation (6)] are named hypotheses; no machine model is defined here.  Exponent `e` of the
logarithm is a parameter: `e = 1/2` gives the new bounds, `e = 1` is the O(n log n) multiplication of [2].

-- Statements: `Bnd`, `Thm1Cost`, `BennettRev`, `ModMulStep`, `ShorCircuitCost`,
--   `RegevCircuitCost`, `cor2_arith`, `cor3_arith_shor`, `cor3_arith_regev`, and the `*_content` lemmas.
-/
namespace ShorC
open Real

/-- `Bnd a e f`: `f(x) ≤ x^a (log x)^(e+o(1))` as `x → ∞`, i.e. for every `ε > 0` there are `C, N` with
`f x ≤ C x^a (log x)^(e+ε)` for `x ≥ N`. -/
def Bnd (a e : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ C N : ℝ, ∀ x ≥ N, f x ≤ C * x ^ a * (Real.log x) ^ (e + ε)

lemma one_le_log_of_three {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  have := Real.exp_one_lt_d9
  rw [Real.le_log_iff_exp_le (by linarith)]; linarith

lemma Bnd.add {a e : ℝ} {f g : ℝ → ℝ} (hf : Bnd a e f) (hg : Bnd a e g) : Bnd a e (fun x => f x + g x) := by
  intro ε hε
  obtain ⟨C, N, h⟩ := hf ε hε
  obtain ⟨D, M, h'⟩ := hg ε hε
  refine ⟨C + D, max N M, fun x hx => ?_⟩
  have h1 := h x (le_trans (le_max_left _ _) hx)
  have h2 := h' x (le_trans (le_max_right _ _) hx)
  simp only; nlinarith

lemma Bnd.const_mul {a e : ℝ} {f : ℝ → ℝ} (hf : Bnd a e f) {c : ℝ} (hc : 0 ≤ c) :
    Bnd a e (fun x => c * f x) := by
  intro ε hε
  obtain ⟨C, N, h⟩ := hf ε hε
  refine ⟨c * C, N, fun x hx => ?_⟩
  have := mul_le_mul_of_nonneg_left (h x hx) hc
  simpa [mul_assoc] using this

lemma Bnd.mono {a e : ℝ} {f g : ℝ → ℝ} (hg : Bnd a e g) (N₀ : ℝ) (h : ∀ x ≥ N₀, f x ≤ g x) :
    Bnd a e f := by
  intro ε hε
  obtain ⟨C, N, h'⟩ := hg ε hε
  exact ⟨C, max N N₀, fun x hx => le_trans (h x (le_trans (le_max_right _ _) hx))
    (h' x (le_trans (le_max_left _ _) hx))⟩

lemma Bnd.weaken {a e a' e' : ℝ} {f : ℝ → ℝ} (hf : Bnd a e f) (ha : a ≤ a') (he : e ≤ e') :
    Bnd a' e' f := by
  intro ε hε
  obtain ⟨C, N, h⟩ := hf ε hε
  refine ⟨|C|, max N 3, fun x hx => ?_⟩
  have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hx
  have hxN : N ≤ x := le_trans (le_max_left _ _) hx
  have hL := one_le_log_of_three hx3
  have h1 : x ^ a ≤ x ^ a' := Real.rpow_le_rpow_of_exponent_le (by linarith) ha
  have h2 : Real.log x ^ (e + ε) ≤ Real.log x ^ (e' + ε) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hxa : 0 ≤ x ^ a := Real.rpow_nonneg (by linarith) _
  have hLe : 0 ≤ Real.log x ^ (e + ε) := Real.rpow_nonneg (by linarith) _
  calc f x ≤ C * x ^ a * Real.log x ^ (e + ε) := h x hxN
    _ ≤ |C| * x ^ a * Real.log x ^ (e + ε) := by
        have := le_abs_self C; gcongr
    _ ≤ |C| * x ^ a' * Real.log x ^ (e' + ε) := by gcongr

lemma Bnd.mul_rpow {a e : ℝ} (b : ℝ) {f : ℝ → ℝ} (hf : Bnd a e f) :
    Bnd (a + b) e (fun x => x ^ b * f x) := by
  intro ε hε
  obtain ⟨C, N, h⟩ := hf ε hε
  refine ⟨C, max N 1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxN : N ≤ x := le_trans (le_max_left _ _) hx
  have hb : 0 ≤ x ^ b := Real.rpow_nonneg (by linarith) _
  calc x ^ b * f x ≤ x ^ b * (C * x ^ a * Real.log x ^ (e + ε)) := mul_le_mul_of_nonneg_left (h x hxN) hb
    _ = C * x ^ (a + b) * Real.log x ^ (e + ε) := by
        rw [Real.rpow_add (show (0:ℝ) < x by linarith) a b]; ring

/-- `x^a` itself is `x^a (log x)^(0+o(1))`. -/
lemma bnd_rpow (a : ℝ) : Bnd a 0 (fun x => x ^ a) := by
  intro ε hε
  refine ⟨1, 3, fun x hx => ?_⟩
  have hL := one_le_log_of_three hx
  have : 1 ≤ Real.log x ^ (0 + ε) := Real.one_le_rpow hL (by linarith)
  have hxa : 0 ≤ x ^ a := Real.rpow_nonneg (by linarith) _
  nlinarith

/-- polylogarithms are dominated by any positive power. -/
lemma polylog_le (s r : ℝ) (hr : 0 < r) : ∃ N : ℝ, ∀ x ≥ N, Real.log x ^ s ≤ x ^ r := by
  have h := (isLittleO_log_rpow_rpow_atTop s hr).bound (c := 1) one_pos
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  refine ⟨max N 3, fun x hx => ?_⟩
  have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hx
  have := hN x (le_trans (le_max_left _ _) hx)
  have h0 : 0 ≤ Real.log x ^ s := Real.rpow_nonneg (by linarith [one_le_log_of_three hx3]) _
  have h1 : 0 ≤ x ^ r := Real.rpow_nonneg (by linarith) _
  rwa [Real.norm_of_nonneg h0, Real.norm_of_nonneg h1, one_mul] at this


lemma Bnd.exists_nonneg {a e : ℝ} {f : ℝ → ℝ} (hf : Bnd a e f) (ε : ℝ) (hε : 0 < ε) :
    ∃ C N : ℝ, 0 ≤ C ∧ ∀ x ≥ N, f x ≤ C * x ^ a * (Real.log x) ^ (e + ε) := by
  obtain ⟨C, N, h⟩ := hf ε hε
  refine ⟨|C|, max N 3, abs_nonneg _, fun x hx => ?_⟩
  have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hx
  have hxa : 0 ≤ x ^ a := Real.rpow_nonneg (by linarith) _
  have hLe : 0 ≤ Real.log x ^ (e + ε) := Real.rpow_nonneg (by linarith [one_le_log_of_three hx3]) _
  calc f x ≤ C * x ^ a * Real.log x ^ (e + ε) := h x (le_trans (le_max_left _ _) hx)
    _ ≤ |C| * x ^ a * Real.log x ^ (e + ε) := by have := le_abs_self C; gcongr

/-- a function bounded by `x^a` (eventually) is `x^a (log x)^(e+o(1))` for `e ≥ 0`. -/
lemma bnd_of_le {a e : ℝ} (he : 0 ≤ e) {f : ℝ → ℝ} (N : ℝ) (h : ∀ x ≥ N, f x ≤ x ^ a) :
    Bnd a e f :=
  ((bnd_rpow a).weaken le_rfl he).mono N h

/-- The factor `x^(1/2) * log x * M(x^(1/2) log x)` of the recursion term of [3] is `x^(3/2)(log x)^(e+o(1))`. -/
lemma term_small_products {e : ℝ} (he : 0 ≤ e) {M : ℝ → ℝ} (hM : Bnd 1 e M) :
    Bnd (3 / 2) e (fun x => x ^ (1 / 2 : ℝ) * (Real.log x * M (x ^ (1 / 2 : ℝ) * Real.log x))) := by
  intro ε hε
  obtain ⟨C, N0, hC, h⟩ := hM.exists_nonneg ε hε
  obtain ⟨N1, hN1⟩ := polylog_le 2 (1 / 2) (by norm_num)
  refine ⟨C * 2 ^ (e + ε), max (max (max N0 1 ^ 2) N1) 3, fun x hx => ?_⟩
  have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hx
  have hxN1 : N1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxN0 : (max N0 1) ^ 2 ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx0 : 0 < x := by linarith
  have hL := one_le_log_of_three hx3
  simp only [← Real.sqrt_eq_rpow]
  set s := Real.sqrt x with hs
  set L := Real.log x with hLdef
  have hss : s * s = x := Real.mul_self_sqrt hx0.le
  have hs1 : max N0 1 ≤ s := by
    rw [hs]; exact Real.le_sqrt_of_sq_le hxN0
  have hs1' : 1 ≤ s := le_trans (le_max_right _ _) hs1
  have hs0 : 0 < s := by linarith
  have hm1 : s ≤ s * L := by nlinarith
  have hm : N0 ≤ s * L := le_trans (le_trans (le_max_left _ _) hs1) hm1
  have hmM := h (s * L) hm
  rw [Real.rpow_one] at hmM
  have hlogm : Real.log (s * L) ≤ 2 * L := by
    rw [Real.log_mul hs0.ne' (by linarith), hs, Real.log_sqrt hx0.le]
    have := Real.log_le_sub_one_of_pos (show 0 < L by linarith)
    linarith
  have hlogm0 : 0 ≤ Real.log (s * L) := Real.log_nonneg (by linarith)
  have hp : 0 ≤ e + ε := by linarith
  have hpow : Real.log (s * L) ^ (e + ε) ≤ 2 ^ (e + ε) * L ^ (e + ε) := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.rpow_le_rpow hlogm0 hlogm hp
  have hL2 : L ^ (2 : ℝ) ≤ s := by
    have := hN1 x hxN1
    rwa [← Real.sqrt_eq_rpow] at this
  have hL2' : L * L ≤ s := by
    have : L ^ (2 : ℝ) = L * L := by rw [Real.rpow_two]; ring
    exact this ▸ hL2
  have hLp : 0 ≤ L ^ (e + ε) := Real.rpow_nonneg (by linarith) _
  have h32 : x ^ (3 / 2 : ℝ) = x * s := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx0, Real.rpow_one, hs,
      Real.sqrt_eq_rpow]
  rw [h32]
  have hM' : M (s * L) ≤ C * (s * L) * (2 ^ (e + ε) * L ^ (e + ε)) :=
    le_trans hmM (by gcongr)
  have h2p : 0 ≤ (2 : ℝ) ^ (e + ε) := Real.rpow_nonneg (by norm_num) _
  calc s * (L * M (s * L)) ≤ s * (L * (C * (s * L) * (2 ^ (e + ε) * L ^ (e + ε)))) := by gcongr
    _ = (C * 2 ^ (e + ε)) * ((s * s) * (L * L)) * L ^ (e + ε) := by ring
    _ ≤ (C * 2 ^ (e + ε)) * ((s * s) * s) * L ^ (e + ε) := by gcongr
    _ = C * 2 ^ (e + ε) * (x * s) * L ^ (e + ε) := by rw [← hss]

/-! ### Hypotheses (named, never axioms) -/

/-- Hypothesis (Theorem 1 of the README, which assumes the multitape multiplier of [1, Sections 2 to 6]):
the size `M n` of fan-in 2 Boolean circuits for `n`-bit multiplication is `n (log n)^(e+o(1))`.
For `e = 1/2` this is Theorem 1; for `e = 1` it is the bound from the multitape multiplication of [2]. -/
def Thm1Cost (e : ℝ) (M : ℝ → ℝ) : Prop := Bnd 1 e M

/-- Hypothesis (Bennett [6], reversible simulation; Corollary 2, first sentence of its proof): a Boolean
circuit of size `s = M n` gives a reversible circuit with `O(s)` gates `R n` and `O(s)` ancillas `A n`. -/
def BennettRev (M R A : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ x ≥ 1, R x ≤ c * M x ∧ A x ≤ c * M x

/-- Hypothesis (Corollary 2, proof, modular and controlled modular multiplication from the reversible
multiplier): the controlled map `|c, y, 0> -> |c, a^c y mod N, 0>` costs `O(R n + n)` gates (a constant number
of multiplications and corrections plus `O(n)` Toffoli gates for the controlled copy) and `O(A n + n)` ancillas. -/
def ModMulStep (R A Rc Ac : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ x ≥ 1, Rc x ≤ c * (R x + x) ∧ Ac x ≤ c * (A x + x)

/-- Hypothesis (Shor [5], as used in the proof of Corollary 3): the factoring circuit uses `O(n)` controlled
modular multiplications by fixed constants, each of cost `Rc n`, and an approximate quantum Fourier
transform with `O(n log n)` gates. -/
def ShorCircuitCost (Rc G : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ x ≥ 1, G x ≤ c * (x * Rc x + x * Real.log x)

/-- Hypothesis (Regev [3, equation (6)] with the multiplication cost `M` inserted, as in the proof of
Corollary 3): with `d = n^(1/2)` and `log D = Θ(n^(1/2))`, the circuit size per run is
`O(log D (d log^3 d + d log log D + n log n) + d poly(log d))`, where the term `n log n` is the cost `M n`
of the multiplications of `n`-bit numbers and `d log^3 d` comes from the recursion
`T(d) = 2 T(d/2) + M(d log d)`, i.e. `T(d) = O(log d · M(d log d))`.  Here `log d` and `log log D` are
bounded by `log n`, and `poly(log d)` by `(log n)^k`. -/
def RegevCircuitCost (M G : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∃ k : ℕ, ∀ x ≥ 3,
    G x ≤ c * (x ^ (1 / 2 : ℝ) * (M x + Real.log x * M (x ^ (1 / 2 : ℝ) * Real.log x)
        + x ^ (1 / 2 : ℝ) * Real.log x) + x ^ (1 / 2 : ℝ) * Real.log x ^ k)

lemma bnd_id {e : ℝ} (he : 0 ≤ e) : Bnd 1 e (fun x => x) :=
  bnd_of_le he 1 (fun x _ => by rw [Real.rpow_one])

/-- Corollary 2 (arithmetic): reversible multiplication and controlled modular multiplication have
`n (log n)^(e+o(1))` gates and ancillas whenever Boolean multiplication has size `n (log n)^(e+o(1))`. -/
theorem cor2_arith {e : ℝ} (he : 0 ≤ e) {M R A Rc Ac : ℝ → ℝ}
    (h1 : Thm1Cost e M) (h2 : BennettRev M R A) (h3 : ModMulStep R A Rc Ac) :
    Bnd 1 e R ∧ Bnd 1 e A ∧ Bnd 1 e Rc ∧ Bnd 1 e Ac := by
  obtain ⟨c, hc, h⟩ := h2
  obtain ⟨d, hd, h'⟩ := h3
  have hR : Bnd 1 e R := (h1.const_mul hc).mono 1 (fun x hx => (h x hx).1)
  have hA : Bnd 1 e A := (h1.const_mul hc).mono 1 (fun x hx => (h x hx).2)
  refine ⟨hR, hA, ?_, ?_⟩
  · exact ((hR.add (bnd_id he)).const_mul hd).mono 1 (fun x hx => (h' x hx).1)
  · exact ((hA.add (bnd_id he)).const_mul hd).mono 1 (fun x hx => (h' x hx).2)

/-- Corollary 3, Shor's circuit [5]: `n^2 (log n)^(e+o(1))` gates. -/
theorem cor3_arith_shor {e : ℝ} (he : 0 ≤ e) {Rc G : ℝ → ℝ}
    (hRc : Bnd 1 e Rc) (h : ShorCircuitCost Rc G) : Bnd 2 e G := by
  obtain ⟨c, hc, hG⟩ := h
  have h1 : Bnd 2 e (fun x => x * Rc x) :=
    ((hRc.mul_rpow 1).weaken (by norm_num) le_rfl).mono 1 (fun x hx => by simp)
  have h2 : Bnd 2 e (fun x => x * Real.log x) := by
    refine bnd_of_le he 1 (fun x hx => ?_)
    have := Real.log_le_sub_one_of_pos (show 0 < x by linarith)
    rw [Real.rpow_two]; nlinarith
  exact ((h1.add h2).const_mul hc).mono 1 hG

/-- Corollary 3, Regev's circuit [3]: `n^(3/2) (log n)^(e+o(1))` gates per run. -/
theorem cor3_arith_regev {e : ℝ} (he : 0 ≤ e) {M G : ℝ → ℝ}
    (hM : Thm1Cost e M) (h : RegevCircuitCost M G) : Bnd (3 / 2) e G := by
  obtain ⟨c, hc, k, hG⟩ := h
  have T1 : Bnd (3 / 2) e (fun x => x ^ (1 / 2 : ℝ) * M x) :=
    ((hM.mul_rpow (1 / 2)).weaken (by norm_num) le_rfl)
  have T2 := term_small_products he hM
  obtain ⟨N3, h3⟩ := polylog_le 1 (1 / 2) (by norm_num)
  obtain ⟨N4, h4⟩ := polylog_le (k : ℝ) 1 (by norm_num)
  have T3 : Bnd (3 / 2) e (fun x => x ^ (1 / 2 : ℝ) * (x ^ (1 / 2 : ℝ) * Real.log x)) := by
    refine bnd_of_le he (max N3 3) (fun x hx => ?_)
    have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hx
    have hx0 : 0 < x := by linarith
    have := h3 x (le_trans (le_max_left _ _) hx)
    rw [Real.rpow_one] at this
    have e1 : x ^ (3 / 2 : ℝ) = x ^ (1 / 2 : ℝ) * x ^ (1 : ℝ) := by
      rw [← Real.rpow_add hx0]; norm_num
    have e2 : x ^ (1 : ℝ) = x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hx0]; norm_num
    have hp : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx0 _
    rw [e1, e2]; nlinarith
  have T4 : Bnd (3 / 2) e (fun x => x ^ (1 / 2 : ℝ) * Real.log x ^ k) := by
    refine bnd_of_le he (max N4 3) (fun x hx => ?_)
    have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hx
    have hx0 : 0 < x := by linarith
    have := h4 x (le_trans (le_max_left _ _) hx)
    rw [Real.rpow_natCast] at this
    have e1 : x ^ (3 / 2 : ℝ) = x ^ (1 / 2 : ℝ) * x ^ (1 : ℝ) := by
      rw [← Real.rpow_add hx0]; norm_num
    have hp : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx0 _
    rw [e1]; exact mul_le_mul_of_nonneg_left this hp.le
  have hF := (((T1.add T2).add T3).add T4).const_mul hc
  refine hF.mono 3 (fun x hx => le_trans (hG x hx) (le_of_eq ?_))
  ring

/-! ### Non-vacuity: instances at `e = 1` (the O(n log n) multiplication of [2]) and failing cases -/

/-- A strictly larger power is not `x^a (log x)^(e+o(1))`. -/
lemma not_bnd_rpow {a a' e : ℝ} (h : a < a') : ¬ Bnd a e (fun x => x ^ a') := by
  intro hB
  obtain ⟨C, N, hC, hb⟩ := hB.exists_nonneg 1 one_pos
  have hr : 0 < (a' - a) / 2 := by linarith
  obtain ⟨N1, h1⟩ := polylog_le (e + 1) ((a' - a) / 2) hr
  obtain ⟨N2, h2⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop hr).eventually_gt_atTop C)
  set x := max (max N N1) (max N2 3) with hx
  have hxN : N ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_of_eq hx.symm)
  have hxN1 : N1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_of_eq hx.symm)
  have hxN2 : N2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_of_eq hx.symm)
  have hx3 : 3 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_of_eq hx.symm)
  have hx0 : 0 < x := by linarith
  have hb' := hb x hxN
  have hl := h1 x hxN1
  have hgt := h2 x hxN2
  set r := (a' - a) / 2 with hrdef
  have hP : 0 < x ^ a * x ^ r := mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.rpow_pos_of_pos hx0 _)
  have hsplit : x ^ a' = (x ^ a * x ^ r) * x ^ r := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; rw [hrdef]; ring
  have hxa : 0 ≤ x ^ a := Real.rpow_nonneg hx0.le _
  have hstep : C * x ^ a * Real.log x ^ (e + 1) ≤ C * (x ^ a * x ^ r) := by
    calc C * x ^ a * Real.log x ^ (e + 1) ≤ C * x ^ a * x ^ r := by gcongr
      _ = C * (x ^ a * x ^ r) := by ring
  have hmain : (x ^ a * x ^ r) * x ^ r ≤ (x ^ a * x ^ r) * C := by
    rw [← hsplit]; nlinarith
  have := le_of_mul_le_mul_left hmain hP
  linarith

lemma bnd_x_log : Bnd 1 1 (fun x => x * Real.log x) := by
  intro ε hε
  refine ⟨1, 3, fun x hx => ?_⟩
  have hL := one_le_log_of_three hx
  have h1 : Real.log x ^ (1 : ℝ) ≤ Real.log x ^ (1 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  rw [Real.rpow_one] at h1
  rw [Real.rpow_one]
  nlinarith

/-- Content of `cor2_arith`: the hypotheses hold together (instance `M(n) = n log n`, the bound of [2]) with
conclusion `n log n`; without `Thm1Cost` the conclusion fails (`M(n) = n^2`). -/
lemma cor2_content :
    (∃ M R A Rc Ac : ℝ → ℝ, Thm1Cost 1 M ∧ BennettRev M R A ∧ ModMulStep R A Rc Ac ∧
      Bnd 1 1 R ∧ Bnd 1 1 A ∧ Bnd 1 1 Rc ∧ Bnd 1 1 Ac) ∧
    (∃ M R A Rc Ac : ℝ → ℝ, BennettRev M R A ∧ ModMulStep R A Rc Ac ∧
      ¬ Thm1Cost 1 M ∧ ¬ Bnd 1 1 R) := by
  refine ⟨?_, ?_⟩
  · have hM : Thm1Cost 1 (fun x => x * Real.log x) := bnd_x_log
    have hB : BennettRev (fun x => x * Real.log x) (fun x => x * Real.log x) (fun x => x * Real.log x) :=
      ⟨1, zero_le_one, fun x _ => ⟨by simp, by simp⟩⟩
    have hS : ModMulStep (fun x => x * Real.log x) (fun x => x * Real.log x)
        (fun x => x * Real.log x + x) (fun x => x * Real.log x + x) :=
      ⟨1, zero_le_one, fun x _ => ⟨by simp, by simp⟩⟩
    exact ⟨_, _, _, _, _, hM, hB, hS, cor2_arith zero_le_one hM hB hS⟩
  · refine ⟨fun x => x ^ (2 : ℝ), fun x => x ^ (2 : ℝ), fun x => x ^ (2 : ℝ),
      fun x => x ^ (2 : ℝ) + x, fun x => x ^ (2 : ℝ) + x,
      ⟨1, zero_le_one, fun x _ => ⟨by simp, by simp⟩⟩,
      ⟨1, zero_le_one, fun x _ => ⟨by simp, by simp⟩⟩, ?_, ?_⟩
    · exact fun h => not_bnd_rpow (a := 1) (a' := 2) (e := 1) (by norm_num) h
    · exact not_bnd_rpow (a := 1) (a' := 2) (e := 1) (by norm_num)

/-- Content of `cor3_arith_shor`: instance with `n^2 log n` (the case of [2]); a failing case without the
hypothesis on `Rc`. -/
lemma cor3_shor_content :
    (∃ Rc G : ℝ → ℝ, Bnd 1 1 Rc ∧ ShorCircuitCost Rc G ∧ Bnd 2 1 G) ∧
    (∃ Rc G : ℝ → ℝ, ShorCircuitCost Rc G ∧ ¬ Bnd 1 1 Rc ∧ ¬ Bnd 2 1 G) := by
  refine ⟨?_, ?_⟩
  · have hR : Bnd 1 1 (fun x => x * Real.log x) := bnd_x_log
    have hS : ShorCircuitCost (fun x => x * Real.log x)
        (fun x => x * (x * Real.log x) + x * Real.log x) :=
      ⟨1, zero_le_one, fun x _ => by simp⟩
    exact ⟨_, _, hR, hS, cor3_arith_shor zero_le_one hR hS⟩
  · have hS : ShorCircuitCost (fun x => x ^ (2 : ℝ)) (fun x => x * x ^ (2 : ℝ) + x * Real.log x) :=
      ⟨1, zero_le_one, fun x _ => by simp⟩
    refine ⟨_, _, hS, not_bnd_rpow (a := 1) (a' := 2) (e := 1) (by norm_num), fun hG => ?_⟩
    apply not_bnd_rpow (a := 2) (a' := 3) (e := 1) (by norm_num)
    refine hG.mono 3 (fun x hx => ?_)
    have hx0 : 0 < x := by linarith
    have hL : 0 ≤ Real.log x := by linarith [one_le_log_of_three hx]
    have : x ^ (3 : ℝ) = x * x ^ (2 : ℝ) := by
      rw [show (3 : ℝ) = 1 + 2 by norm_num, Real.rpow_add hx0, Real.rpow_one]
    rw [this]; nlinarith

/-- Content of `cor3_arith_regev`: instance `M(n) = n log n` gives `n^(3/2) log n`; with `M(n) = n^2` the
hypotheses on `G` hold but the conclusion fails. -/
lemma cor3_regev_content :
    (∃ M G : ℝ → ℝ, Thm1Cost 1 M ∧ RegevCircuitCost M G ∧ Bnd (3 / 2) 1 G) ∧
    (∃ M G : ℝ → ℝ, RegevCircuitCost M G ∧ ¬ Thm1Cost 1 M ∧ ¬ Bnd (3 / 2) 1 G) := by
  refine ⟨?_, ?_⟩
  · have hM : Thm1Cost 1 (fun x => x * Real.log x) := bnd_x_log
    have hS : RegevCircuitCost (fun x => x * Real.log x) (fun x =>
        x ^ (1 / 2 : ℝ) * ((x * Real.log x) + Real.log x *
          ((x ^ (1 / 2 : ℝ) * Real.log x) * Real.log (x ^ (1 / 2 : ℝ) * Real.log x))
          + x ^ (1 / 2 : ℝ) * Real.log x) + x ^ (1 / 2 : ℝ) * Real.log x ^ 0) :=
      ⟨1, zero_le_one, 0, fun x _ => by simp⟩
    exact ⟨_, _, hM, hS, cor3_arith_regev zero_le_one hM hS⟩
  · have hS : RegevCircuitCost (fun x => x ^ (2 : ℝ)) (fun x =>
        x ^ (1 / 2 : ℝ) * (x ^ (2 : ℝ) + Real.log x * (x ^ (1 / 2 : ℝ) * Real.log x) ^ (2 : ℝ)
          + x ^ (1 / 2 : ℝ) * Real.log x) + x ^ (1 / 2 : ℝ) * Real.log x ^ 0) :=
      ⟨1, zero_le_one, 0, fun x _ => by simp⟩
    refine ⟨_, _, hS, not_bnd_rpow (a := 1) (a' := 2) (e := 1) (by norm_num), fun hG => ?_⟩
    apply not_bnd_rpow (a := 3 / 2) (a' := 5 / 2) (e := 1) (by norm_num)
    refine hG.mono 3 (fun x hx => ?_)
    have hx0 : 0 < x := by linarith
    have hL : 0 ≤ Real.log x := by linarith [one_le_log_of_three hx]
    have hp : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx0 _
    have : x ^ (5 / 2 : ℝ) = x ^ (1 / 2 : ℝ) * x ^ (2 : ℝ) := by
      rw [← Real.rpow_add hx0]; norm_num
    rw [this]
    have h1 : 0 ≤ (x ^ (1 / 2 : ℝ) * Real.log x) ^ (2 : ℝ) := Real.rpow_nonneg (mul_nonneg hp.le hL) _
    have h2 : 0 ≤ x ^ (1 / 2 : ℝ) * Real.log x := mul_nonneg hp.le hL
    have h3 : 0 ≤ Real.log x * (x ^ (1 / 2 : ℝ) * Real.log x) ^ (2 : ℝ) := mul_nonneg hL h1
    have h4 : 0 ≤ x ^ (1 / 2 : ℝ) * Real.log x ^ 0 := by positivity
    nlinarith [mul_nonneg hp.le h3, mul_nonneg hp.le h2]

#print axioms cor2_arith
#print axioms cor3_arith_shor
#print axioms cor3_arith_regev
#print axioms cor2_content
#print axioms cor3_shor_content
#print axioms cor3_regev_content

end ShorC
