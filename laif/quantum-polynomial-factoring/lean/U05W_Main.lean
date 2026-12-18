import U05W_Cost
import U05C2_Asymp

/-!
# Cost of small degree extraction for a divisor set of range `t`

Lean: cost model with named primitive costs. The primitives are `RingOpCost`, `OpCount`, `Prop2Cost`,
`Prop3Cost`, `ModCompCost`, `PowerCost`, `Lemma42Cost` (see `U05W_Cost`).

* `recursion_cost`: the recursive splitting costs at most `C n t^(γ+ε) (⌈log₂ k⌉ + 1) polylog`.
* `prep_cost`: the powers `X^{q^u} mod f`, `u ∈ S ∪ T`, cost `Õ(n (t^{α+ε} + t^β))`.
* `smallExtraction_cost`: the total, with explicit exponent `γ + ε`, `γ = max α β`.
* `smallExtraction_asymp`: the total is `n^{1+o(1)} t^γ poly(log q)` in the sense of `Bnd`.
-/

namespace U05W
open Filter Topology

theorem clog_succ_le {n t k : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) {x : ℝ} (hx : 0 ≤ x)
    (hk : (k : ℝ) ≤ (t : ℝ) ^ x) : ((Nat.clog 2 k + 1 : ℕ) : ℝ) ≤ (⌈x⌉₊ + 1) * PL n := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast ht.trans htn
  have h1 : (t : ℝ) ^ x ≤ (n : ℝ) ^ x := Real.rpow_le_rpow (by linarith) (by exact_mod_cast htn) hx
  have h2 : (n : ℝ) ^ x ≤ (n : ℝ) ^ (⌈x⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le hn' (Nat.le_ceil x)
  rw [Real.rpow_natCast] at h2
  have h3 : k ≤ n ^ ⌈x⌉₊ := by exact_mod_cast (hk.trans (h1.trans h2))
  have h4 : n ≤ 2 ^ (Nat.log 2 n + 1) := (Nat.lt_pow_succ_log_self (by norm_num) n).le
  have h5 : k ≤ 2 ^ ((Nat.log 2 n + 1) * ⌈x⌉₊) := by
    calc k ≤ n ^ ⌈x⌉₊ := h3
      _ ≤ (2 ^ (Nat.log 2 n + 1)) ^ ⌈x⌉₊ := Nat.pow_le_pow_left h4 _
      _ = _ := (pow_mul _ _ _).symm
  have h6 := Nat.clog_le_of_le_pow h5
  have h7 : (Nat.clog 2 k : ℝ) ≤ ((Nat.log 2 n : ℝ) + 1) * ⌈x⌉₊ := by exact_mod_cast h6
  have hm : (0 : ℝ) ≤ ⌈x⌉₊ := Nat.cast_nonneg _
  have hl : (0 : ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
  unfold PL
  push_cast
  nlinarith

/-- Size facts for the exponents. -/
theorem rpow_facts {t : ℝ} (ht : 1 ≤ t) {α β ea eb ec : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hea : 0 ≤ ea)
    (heb : 0 ≤ eb) (hec : 0 ≤ ec) :
    1 ≤ t ^ (max α β + (max ea eb + ec)) ∧
    t ^ ec * t ^ (β + eb) ≤ t ^ (max α β + (max ea eb + ec)) ∧
    t ^ (α + ea) ≤ t ^ (max α β + (max ea eb + ec)) ∧
    t ^ (α + ea + ec) ≤ t ^ (max α β + (max ea eb + ec)) ∧
    t ^ (β + eb) ≤ t ^ (max α β + (max ea eb + ec)) := by
  have t0 : 0 < t := by linarith
  have a1 := le_max_left α β
  have a2 := le_max_right α β
  have b1 := le_max_left ea eb
  have b2 := le_max_right ea eb
  have m := fun {x y : ℝ} (h : x ≤ y) => Real.rpow_le_rpow_of_exponent_le ht h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Real.one_le_rpow ht (by positivity)
  · rw [← Real.rpow_add t0]; exact m (by linarith)
  · exact m (by linarith)
  · exact m (by linarith)
  · exact m (by linarith)

/-- The recursive splitting costs at most `(⌈log₂ k⌉ + 1)` levels of `n · W`. -/
theorem recursion_cost {n t k d0 e : ℕ} {s : ℕ → Node → ℕ} {c2 c3 ring : ℕ → ℝ}
    {ops Co Cr C3 L M α β ea eb ec : ℝ} {S T : List (ℕ × ℕ × ℕ)}
    (ht : 1 ≤ t) (htn : t ≤ n) (hd0 : d0 ≤ n) (hL : 2 ≤ L)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hea : 0 ≤ ea) (heb : 0 ≤ eb) (hec : 0 ≤ ec)
    (hM : 0 ≤ M) (hMt : M ≤ (t : ℝ) ^ (α + ea))
    (hSz : (setSize S : ℝ) ≤ (t : ℝ) ^ (β + eb)) (hTz : (setSize T : ℝ) ≤ (t : ℝ) ^ (β + eb))
    (hc : (S.length : ℝ) ≤ (t : ℝ) ^ ec) (hc' : (T.length : ℝ) ≤ (t : ℝ) ^ ec)
    (hk : k ≤ setSize S * setSize T)
    (hCo : 0 ≤ Co) (hCr : 0 ≤ Cr) (hC3 : 0 ≤ C3)
    (hr : RingOpCost ring Cr e n L)
    (ho : OpCount ops Co e n S.length T.length (setSize S) (setSize T))
    (h2 : Prop2Cost c2 ring ops) (h3 : Prop3Cost c3 C3 e n L M) :
    totalCost c2 c3 s d0 k ≤
      (⌈2 * (β + eb)⌉₊ + 1) * (4 * Co * Cr + 2 * C3) * n *
        (t : ℝ) ^ (max α β + (max ea eb + ec)) * PL n ^ (2 * e + 1) * L ^ e := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have t0 : (0 : ℝ) < t := by linarith
  obtain ⟨f1, f2, f3, f4, f5⟩ := rpow_facts ht' hα hβ hea heb hec
  set Tt : ℝ := (t : ℝ) ^ (max α β + (max ea eb + ec)) with hTt
  have hpl := one_le_PL n
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hS0 : (0 : ℝ) ≤ setSize S := Nat.cast_nonneg _
  have hT0 : (0 : ℝ) ≤ setSize T := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ S.length := Nat.cast_nonneg _
  have hc0' : (0 : ℝ) ≤ T.length := Nat.cast_nonneg _
  have hnode := nodeCost_le c2 c3 ring hr ho h2 h3 hCr hCo hC3 hL0 hM hc0 hc0' hS0 hT0
  -- per-degree cost
  set W : ℝ := Co * (S.length + T.length) * (setSize S + setSize T) * PL n ^ e * (Cr * PL n ^ e * L ^ e) +
        C3 * (M + 1) * PL n ^ e * L ^ e with hW
  have hW0 : 0 ≤ W := by positivity
  have hsum := totalCost_le c2 c3 W hW0 (fun x => by rw [hW]; exact hnode x) s d0 k
  -- bound W
  have hPe : 1 ≤ PL n ^ e := one_le_pow₀ hpl
  have hLe : 0 ≤ L ^ e := by positivity
  have hPe2 : PL n ^ e ≤ PL n ^ (2 * e) := pow_le_pow_right₀ hpl (by omega)
  have hPP : PL n ^ e * PL n ^ e = PL n ^ (2 * e) := by rw [← pow_add]; ring_nf
  have hA : Co * (S.length + T.length) * (setSize S + setSize T) * PL n ^ e * (Cr * PL n ^ e * L ^ e) ≤
      4 * Co * Cr * Tt * PL n ^ (2 * e) * L ^ e := by
    have e1 : (S.length : ℝ) + T.length ≤ 2 * (t : ℝ) ^ ec := by linarith
    have e2 : (setSize S : ℝ) + setSize T ≤ 2 * (t : ℝ) ^ (β + eb) := by linarith
    have e3 : ((S.length : ℝ) + T.length) * (setSize S + setSize T) ≤ 4 * Tt := by
      calc ((S.length : ℝ) + T.length) * (setSize S + setSize T)
          ≤ (2 * (t : ℝ) ^ ec) * (2 * (t : ℝ) ^ (β + eb)) :=
            mul_le_mul e1 e2 (by positivity) (by positivity)
        _ = 4 * ((t : ℝ) ^ ec * (t : ℝ) ^ (β + eb)) := by ring
        _ ≤ 4 * Tt := by linarith
    have : Co * (S.length + T.length) * (setSize S + setSize T) * PL n ^ e * (Cr * PL n ^ e * L ^ e) =
        Co * Cr * (((S.length : ℝ) + T.length) * (setSize S + setSize T)) * (PL n ^ e * PL n ^ e) * L ^ e := by
      ring
    rw [this, hPP]
    have hh : Co * Cr * (((S.length : ℝ) + T.length) * (setSize S + setSize T)) ≤ Co * Cr * (4 * Tt) :=
      mul_le_mul_of_nonneg_left e3 (by positivity)
    calc _ ≤ Co * Cr * (4 * Tt) * PL n ^ (2 * e) * L ^ e := by gcongr
      _ = _ := by ring
  have hB : C3 * (M + 1) * PL n ^ e * L ^ e ≤ 2 * C3 * Tt * PL n ^ (2 * e) * L ^ e := by
    have : M + 1 ≤ 2 * Tt := by
      have : (1 : ℝ) ≤ (t : ℝ) ^ (α + ea) := Real.one_le_rpow ht' (by positivity)
      linarith
    calc C3 * (M + 1) * PL n ^ e * L ^ e ≤ C3 * (2 * Tt) * PL n ^ e * L ^ e := by gcongr
      _ ≤ C3 * (2 * Tt) * PL n ^ (2 * e) * L ^ e := by gcongr
      _ = _ := by ring
  have hWle : W ≤ (4 * Co * Cr + 2 * C3) * Tt * PL n ^ (2 * e) * L ^ e := by
    have : (4 * Co * Cr + 2 * C3) * Tt * PL n ^ (2 * e) * L ^ e =
        4 * Co * Cr * Tt * PL n ^ (2 * e) * L ^ e + 2 * C3 * Tt * PL n ^ (2 * e) * L ^ e := by ring
    rw [this]; linarith
  -- number of levels
  have hkx : (k : ℝ) ≤ (t : ℝ) ^ (2 * (β + eb)) := by
    have h1 : (k : ℝ) ≤ (setSize S : ℝ) * setSize T := by exact_mod_cast hk
    have h2 : (setSize S : ℝ) * setSize T ≤ (t : ℝ) ^ (β + eb) * (t : ℝ) ^ (β + eb) :=
      mul_le_mul hSz hTz hT0 (by positivity)
    have h3 : (t : ℝ) ^ (β + eb) * (t : ℝ) ^ (β + eb) = (t : ℝ) ^ (2 * (β + eb)) := by
      rw [← Real.rpow_add t0]; ring_nf
    linarith
  have hlev := clog_succ_le ht htn (by positivity) hkx
  have hd : (d0 : ℝ) ≤ n := by exact_mod_cast hd0
  have hlev0 : (0 : ℝ) ≤ ((Nat.clog 2 k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hWle0 : 0 ≤ (4 * Co * Cr + 2 * C3) * Tt * PL n ^ (2 * e) * L ^ e := hW0.trans hWle
  calc totalCost c2 c3 s d0 k ≤ ((Nat.clog 2 k + 1 : ℕ) : ℝ) * (d0 * W) := hsum
    _ ≤ ((⌈2 * (β + eb)⌉₊ + 1) * PL n) * (n * ((4 * Co * Cr + 2 * C3) * Tt * PL n ^ (2 * e) * L ^ e)) := by
        apply mul_le_mul hlev _ (by positivity) (by positivity)
        exact mul_le_mul hd hWle hW0 hn0
    _ = _ := by ring_nf


/-- The preparatory step: the powers `X^{q^u} mod f`, `u ∈ S ∪ T`, for `deg f = n`. -/
theorem prep_cost {n t e : ℕ} {prep cm cf Cm Cf L M α β ea eb ec : ℝ} {S T : List (ℕ × ℕ × ℕ)}
    (ht : 1 ≤ t) (hL : 2 ≤ L)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hea : 0 ≤ ea) (heb : 0 ≤ eb) (hec : 0 ≤ ec)
    (hM : 0 ≤ M) (hMt : M ≤ (t : ℝ) ^ (α + ea))
    (hSm : ∀ p ∈ S, (p.1 : ℝ) ≤ Real.exp M ∧ (p.2.1 : ℝ) ≤ Real.exp M)
    (hTm : ∀ p ∈ T, (p.1 : ℝ) ≤ Real.exp M ∧ (p.2.1 : ℝ) ≤ Real.exp M)
    (hSz : (setSize S : ℝ) ≤ (t : ℝ) ^ (β + eb)) (hTz : (setSize T : ℝ) ≤ (t : ℝ) ^ (β + eb))
    (hc : (S.length : ℝ) ≤ (t : ℝ) ^ ec) (hc' : (T.length : ℝ) ≤ (t : ℝ) ^ ec)
    (hCm : 0 ≤ Cm) (hCf : 0 ≤ Cf)
    (hcm : ModCompCost cm Cm e n n L) (hcf : PowerCost cf Cf e n L)
    (hl : Lemma42Cost prep cm cf S T) :
    prep ≤ (18 * Cm + Cf) * n * (t : ℝ) ^ (max α β + (max ea eb + ec)) * PL n ^ e * L ^ e := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  obtain ⟨f1, f2, f3, f4, f5⟩ := rpow_facts ht' hα hβ hea heb hec
  set Tt : ℝ := (t : ℝ) ^ (max α β + (max ea eb + ec)) with hTt
  have hpl := one_le_PL n
  have hPe : 1 ≤ PL n ^ e := one_le_pow₀ hpl
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hLe : (1 : ℝ) ≤ L ^ e := one_le_pow₀ (by linarith)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have c1 := compCount_le S hM hSm
  have c2 := compCount_le T hM hTm
  have hcnt : ((compCount S + compCount T : ℕ) : ℝ) ≤ 18 * Tt := by
    push_cast
    have hM1 : 4 * M + 3 ≤ 7 * (t : ℝ) ^ (α + ea) := by
      have : (1 : ℝ) ≤ (t : ℝ) ^ (α + ea) := Real.one_le_rpow ht' (by positivity)
      linarith
    have e1 : ((S.length : ℝ) + T.length) * (4 * M + 3) ≤ (2 * (t : ℝ) ^ ec) * (7 * (t : ℝ) ^ (α + ea)) := by
      apply mul_le_mul (by linarith) hM1 (by positivity) (by positivity)
    have e2 : (t : ℝ) ^ ec * (t : ℝ) ^ (α + ea) = (t : ℝ) ^ (α + ea + ec) := by
      rw [← Real.rpow_add (by linarith)]; ring_nf
    nlinarith
  have hcm' := hcm.2
  have hcm0 := hcm.1
  have hcf' := hcf.2
  calc prep ≤ ((compCount S + compCount T : ℕ) : ℝ) * cm + cf := hl
    _ ≤ (18 * Tt) * (Cm * n * PL n ^ e * L ^ e) + Cf * n * L ^ e := by
        gcongr
    _ ≤ _ := by
        have : Cf * n * L ^ e ≤ Cf * n * Tt * PL n ^ e * L ^ e := by
          have h1 : (1 : ℝ) ≤ Tt * PL n ^ e := by nlinarith
          have : 0 ≤ Cf * n * L ^ e := by positivity
          nlinarith
        nlinarith

/-- Lean: cost model with named primitive costs. The total cost of small degree extraction for a divisor set
of range `t ≤ n` and input degree `n`: the powers `X^{q^u} mod f`, `u ∈ S ∪ T`, followed by the recursive
splitting of the product over the `k ≤ |S||T|` pair polynomials. With `γ = max α β` and the explicit
`o(1)` terms `ea`, `eb` (exponents of the magnitude and of the sizes) and `ec` (exponent of the number
`c, c'` of progressions), the total is at most
`C · n · t^(γ + max ea eb + ec) · (polylog n) · L^e`. The primitives: `RingOpCost`, `OpCount`, `Prop2Cost`,
`Prop3Cost`, `ModCompCost`, `PowerCost`, `Lemma42Cost`. -/
theorem smallExtraction_cost {n t k d0 e : ℕ} {s : ℕ → Node → ℕ} {c2 c3 ring : ℕ → ℝ}
    {ops Co Cr C3 Cm Cf cm cf prep L M α β ea eb ec : ℝ} {S T : List (ℕ × ℕ × ℕ)}
    (ht : 1 ≤ t) (htn : t ≤ n) (hd0 : d0 ≤ n) (hL : 2 ≤ L)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hea : 0 ≤ ea) (heb : 0 ≤ eb) (hec : 0 ≤ ec)
    (hM : 0 ≤ M) (hMt : M ≤ (t : ℝ) ^ (α + ea))
    (hSm : ∀ p ∈ S, (p.1 : ℝ) ≤ Real.exp M ∧ (p.2.1 : ℝ) ≤ Real.exp M)
    (hTm : ∀ p ∈ T, (p.1 : ℝ) ≤ Real.exp M ∧ (p.2.1 : ℝ) ≤ Real.exp M)
    (hSz : (setSize S : ℝ) ≤ (t : ℝ) ^ (β + eb)) (hTz : (setSize T : ℝ) ≤ (t : ℝ) ^ (β + eb))
    (hc : (S.length : ℝ) ≤ (t : ℝ) ^ ec) (hc' : (T.length : ℝ) ≤ (t : ℝ) ^ ec)
    (hk : k ≤ setSize S * setSize T)
    (hCo : 0 ≤ Co) (hCr : 0 ≤ Cr) (hC3 : 0 ≤ C3) (hCm : 0 ≤ Cm) (hCf : 0 ≤ Cf)
    (hr : RingOpCost ring Cr e n L)
    (ho : OpCount ops Co e n S.length T.length (setSize S) (setSize T))
    (h2 : Prop2Cost c2 ring ops) (h3 : Prop3Cost c3 C3 e n L M)
    (hcm : ModCompCost cm Cm e n n L) (hcf : PowerCost cf Cf e n L)
    (hl : Lemma42Cost prep cm cf S T) :
    prep + totalCost c2 c3 s d0 k ≤
      ((⌈2 * (β + eb)⌉₊ + 1) * (4 * Co * Cr + 2 * C3) + (18 * Cm + Cf)) * n *
        (t : ℝ) ^ (max α β + (max ea eb + ec)) * PL n ^ (2 * e + 1) * L ^ e := by
  have h1 := recursion_cost (s := s) ht htn hd0 hL hα hβ hea heb hec hM hMt hSz hTz hc hc' hk hCo hCr hC3 hr ho h2 h3
  have h2' := prep_cost ht hL hα hβ hea heb hec hM hMt hSm hTm hSz hTz hc hc' hCm hCf hcm hcf hl
  have hpl := one_le_PL n
  have hPe : PL n ^ e ≤ PL n ^ (2 * e + 1) := pow_le_pow_right₀ hpl (by omega)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hT0 : (0 : ℝ) ≤ (t : ℝ) ^ (max α β + (max ea eb + ec)) := by positivity
  have hLe : (0 : ℝ) ≤ L ^ e := by positivity
  have : (18 * Cm + Cf) * n * (t : ℝ) ^ (max α β + (max ea eb + ec)) * PL n ^ e * L ^ e ≤
      (18 * Cm + Cf) * n * (t : ℝ) ^ (max α β + (max ea eb + ec)) * PL n ^ (2 * e + 1) * L ^ e := by
    gcongr
  nlinarith


/-- Asymptotic form: with `ε_α, ε_β, ε_c → 0` the exponents of the magnitude, of the sizes and of the number
of progressions at range `t`, the total cost is `n^{1+o(1)} t^{max α β} poly(log q)`: there is a single
polynomial degree `C` in `L = log q + 2` such that for every `δ > 0` the constant `K` works for all
instances, whatever `n ≥ t`, `k`, `d0`, the splitting rule and the cost functions are. -/
theorem smallExtraction_asymp {εa εb εc : ℕ → ℝ} (hεa : Tendsto εa atTop (𝓝 0))
    (hεb : Tendsto εb atTop (𝓝 0)) (hεc : Tendsto εc atTop (𝓝 0))
    (hεa0 : ∀ t, 0 ≤ εa t) (hεb0 : ∀ t, 0 ≤ εb t) (hεc0 : ∀ t, 0 ≤ εc t)
    {α β Co Cr C3 Cm Cf : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hCo : 0 ≤ Co) (hCr : 0 ≤ Cr) (hC3 : 0 ≤ C3) (hCm : 0 ≤ Cm) (hCf : 0 ≤ Cf) (e : ℕ) :
    ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 ≤ K ∧
      ∀ (n t k d0 : ℕ) (s : ℕ → Node → ℕ) (c2 c3 ring : ℕ → ℝ)
        (ops cm cf prep L M : ℝ) (S T : List (ℕ × ℕ × ℕ)),
      1 ≤ t → t ≤ n → d0 ≤ n → 2 ≤ L → 0 ≤ M → M ≤ (t : ℝ) ^ (α + εa t) →
      (∀ p ∈ S, (p.1 : ℝ) ≤ Real.exp M ∧ (p.2.1 : ℝ) ≤ Real.exp M) →
      (∀ p ∈ T, (p.1 : ℝ) ≤ Real.exp M ∧ (p.2.1 : ℝ) ≤ Real.exp M) →
      (setSize S : ℝ) ≤ (t : ℝ) ^ (β + εb t) → (setSize T : ℝ) ≤ (t : ℝ) ^ (β + εb t) →
      (S.length : ℝ) ≤ (t : ℝ) ^ εc t → (T.length : ℝ) ≤ (t : ℝ) ^ εc t →
      k ≤ setSize S * setSize T →
      RingOpCost ring Cr e n L → OpCount ops Co e n S.length T.length (setSize S) (setSize T) →
      Prop2Cost c2 ring ops → Prop3Cost c3 C3 e n L M →
      ModCompCost cm Cm e n n L → PowerCost cf Cf e n L → Lemma42Cost prep cm cf S T →
      prep + totalCost c2 c3 s d0 k ≤ K * (n : ℝ) ^ (1 + δ) * (t : ℝ) ^ (max α β) * L ^ C := by
  obtain ⟨Cpl, hCpl⟩ := U05C2.bnd_polylog (2 * e + 1)
  refine ⟨e + Cpl, fun δ hδ => ?_⟩
  have hδ2 : 0 < δ / 2 := by linarith
  have hε : Tendsto (fun t => max (εa t) (εb t) + εc t) atTop (𝓝 0) := by
    have := (hεa.max hεb).add hεc
    simpa using this
  obtain ⟨K1, hK1, hK1'⟩ := U05C2.exists_K_rpow hε hδ2
  obtain ⟨K2, hK2, hK2'⟩ := hCpl (δ / 2) hδ2
  obtain ⟨Bb, hBb⟩ := hεb.bddAbove_range
  have hBb' : ∀ t, εb t ≤ Bb := fun t => hBb ⟨t, rfl⟩
  have hBb0 : 0 ≤ Bb := (hεb0 0).trans (hBb' 0)
  set A : ℝ := (2 * (β + Bb) + 2) * (4 * Co * Cr + 2 * C3) + (18 * Cm + Cf) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A * K1 * K2, by positivity, ?_⟩
  intro n t k d0 s c2 c3 ring ops cm cf prep L M S T ht htn hd0 hL hM hMt hSm hTm hSz hTz hc hc' hk hr ho h2 h3 hcm hcf hl
  have h := smallExtraction_cost (s := s) (c2 := c2) (c3 := c3) (e := e) ht htn hd0 hL hα hβ (hεa0 t) (hεb0 t)
    (hεc0 t) hM hMt hSm hTm hSz hTz hc hc' hk hCo hCr hC3 hCm hCf hr ho h2 h3 hcm hcf hl
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have t0 : (0 : ℝ) < t := by linarith
  have hn1 : 1 ≤ n := ht.trans htn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have n0 : (0 : ℝ) < n := by linarith
  have hL0 : (0 : ℝ) ≤ L := by linarith
  -- coefficient
  have hcoef : ((⌈2 * (β + εb t)⌉₊ + 1 : ℝ) * (4 * Co * Cr + 2 * C3) + (18 * Cm + Cf)) ≤ A := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 2 * (β + εb t) by have := hεb0 t; positivity)
    have h2 := hBb' t
    have : (⌈2 * (β + εb t)⌉₊ + 1 : ℝ) ≤ 2 * (β + Bb) + 2 := by linarith
    rw [hA]
    have : 0 ≤ 4 * Co * Cr + 2 * C3 := by positivity
    gcongr
  have hpow : (t : ℝ) ^ (max α β + (max (εa t) (εb t) + εc t)) =
      (t : ℝ) ^ (max α β) * (t : ℝ) ^ (max (εa t) (εb t) + εc t) := Real.rpow_add t0 _ _
  have hte : (t : ℝ) ^ (max (εa t) (εb t) + εc t) ≤ K1 * (n : ℝ) ^ (δ / 2) := by
    refine (hK1' t ht).trans ?_
    have : (t : ℝ) ^ (δ / 2) ≤ (n : ℝ) ^ (δ / 2) := Real.rpow_le_rpow t0.le (by exact_mod_cast htn) hδ2.le
    nlinarith
  have hP := (hK2' n hn1 L hL).2
  have hP' : PL n ^ (2 * e + 1) ≤ K2 * (n : ℝ) ^ (δ / 2) * L ^ Cpl := by
    have : PL n ^ (2 * e + 1) = ((Nat.log 2 n : ℝ) + 2) ^ (2 * e + 1) := rfl
    rw [this]; simpa using hP
  have hnn : (n : ℝ) * (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (δ / 2) = (n : ℝ) ^ (1 + δ) := by
    rw [Real.rpow_add n0, Real.rpow_one, mul_assoc, ← Real.rpow_add n0]; ring_nf
  have hLL : L ^ e * L ^ Cpl = L ^ (e + Cpl) := (pow_add _ _ _).symm
  have hT0 : (0 : ℝ) ≤ (t : ℝ) ^ (max α β) := by positivity
  have hKn : (0 : ℝ) ≤ (n : ℝ) ^ (δ / 2) := by positivity
  have hpl0 : (0 : ℝ) ≤ PL n ^ (2 * e + 1) := by have := one_le_PL n; positivity
  calc prep + totalCost c2 c3 s d0 k
      ≤ ((⌈2 * (β + εb t)⌉₊ + 1 : ℝ) * (4 * Co * Cr + 2 * C3) + (18 * Cm + Cf)) * n *
        (t : ℝ) ^ (max α β + (max (εa t) (εb t) + εc t)) * PL n ^ (2 * e + 1) * L ^ e := h
    _ ≤ A * n * ((t : ℝ) ^ (max α β) * (K1 * (n : ℝ) ^ (δ / 2))) *
        (K2 * (n : ℝ) ^ (δ / 2) * L ^ Cpl) * L ^ e := by
        rw [hpow]
        gcongr
    _ = A * K1 * K2 * ((n : ℝ) * (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (δ / 2)) * (t : ℝ) ^ (max α β) *
        (L ^ e * L ^ Cpl) := by ring
    _ = _ := by rw [hnn, hLL]

end U05W
