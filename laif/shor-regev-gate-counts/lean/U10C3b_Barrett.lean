import Mathlib
import U10C3b_NFB
/-! Reduction modulo a hard-wired `n`-bit modulus by multiplication with a precomputed reciprocal. -/
namespace U10C3b

/-- The reciprocal constant `⌊2^(2n) / N⌋`. -/
def recip (n N : ℕ) : ℕ := 2 ^ (2 * n) / N

/-- The quotient estimate. -/
def qEst (n N X : ℕ) : ℕ := X * recip n N / 2 ^ (2 * n)

lemma recip_mul_le (n N : ℕ) : recip n N * N ≤ 2 ^ (2 * n) := Nat.div_mul_le_self _ _

lemma recip_lt (n N : ℕ) (hN : 0 < N) : 2 ^ (2 * n) < (recip n N + 1) * N := by
  have h1 := Nat.div_add_mod (2 ^ (2 * n)) N
  have h2 := Nat.mod_lt (2 ^ (2 * n)) hN
  unfold recip
  nlinarith

lemma recip_le (n N : ℕ) (hN : 0 < N) (hN1 : 2 ^ n ≤ 2 * N) : recip n N ≤ 2 ^ (n + 1) := by
  have h := recip_mul_le n N
  have e : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [← pow_add]; ring_nf
  have : recip n N * N ≤ 2 ^ (n + 1) * N := by
    calc recip n N * N ≤ 2 ^ (2 * n) := h
      _ = 2 ^ n * 2 ^ n := e
      _ ≤ (2 * N) * 2 ^ n := Nat.mul_le_mul_right _ hN1
      _ = 2 ^ (n + 1) * N := by ring
  exact Nat.le_of_mul_le_mul_right this hN

lemma qEst_mul_le (n N X : ℕ) (hN : 0 < N) : qEst n N X * N ≤ X := by
  have hA : 0 < 2 ^ (2 * n) := by positivity
  have h1 : qEst n N X * 2 ^ (2 * n) ≤ X * recip n N := Nat.div_mul_le_self _ _
  have h2 := recip_mul_le n N
  apply Nat.le_of_mul_le_mul_right _ hA
  calc qEst n N X * N * 2 ^ (2 * n) = (qEst n N X * 2 ^ (2 * n)) * N := by ring
    _ ≤ (X * recip n N) * N := Nat.mul_le_mul_right _ h1
    _ = X * (recip n N * N) := by ring
    _ ≤ X * 2 ^ (2 * n) := Nat.mul_le_mul_left _ h2

lemma lt_qEst (n N X : ℕ) (hN : 0 < N) (hX : X < 2 ^ (2 * n)) : X < qEst n N X * N + 2 * N := by
  set A := 2 ^ (2 * n) with hA
  have hApos : 0 < A := by positivity
  have h1 : X * recip n N < A * (qEst n N X + 1) := by
    have := Nat.lt_mul_div_succ (X * recip n N) hApos
    exact this
  have h2 := recip_lt n N hN
  by_contra hcon
  push_neg at hcon
  have h3 : (qEst n N X + 2) * N * A ≤ X * A := Nat.mul_le_mul_right _ (by nlinarith)
  have h4 : X * A ≤ X * ((recip n N + 1) * N) := Nat.mul_le_mul_left _ h2.le
  have h5 : X * recip n N * N < A * (qEst n N X + 1) * N := Nat.mul_lt_mul_of_pos_right h1 hN
  have h6 : X * N < A * N := Nat.mul_lt_mul_of_pos_right hX hN
  nlinarith

lemma qEst_lt (n N X : ℕ) (hN : 0 < N) (hN1 : 2 ^ n ≤ 2 * N) (hX : X < 2 ^ (2 * n)) :
    qEst n N X < 2 ^ (n + 1) := by
  have h := qEst_mul_le n N X hN
  have e : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [← pow_add]; ring_nf
  have hp : 0 < 2 ^ n := by positivity
  apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ n)
  calc qEst n N X * 2 ^ n ≤ qEst n N X * (2 * N) := Nat.mul_le_mul_left _ hN1
    _ = 2 * (qEst n N X * N) := by ring
    _ ≤ 2 * X := Nat.mul_le_mul_left _ h
    _ < 2 * (2 ^ n * 2 ^ n) := by rw [e] at hX; omega
    _ = 2 ^ (n + 1) * 2 ^ n := by ring

lemma mod_sub_aux (X y r M : ℕ) (hr : r < M) (h : X = y + r) : (X % M + M - y % M) % M = r := by
  have hM : 0 < M := by omega
  have hy : y % M < M := Nat.mod_lt y hM
  set t := X % M + M - y % M with ht
  have e : t + y % M = X % M + M := by omega
  have h1 : (t + y) % M = (y + r) % M := by
    calc (t + y) % M = (t + y % M) % M := (Nat.add_mod_mod t y M).symm
      _ = (X % M + M) % M := by rw [e]
      _ = X % M := by simp
      _ = (y + r) % M := by rw [h]
  have h2 : t + y ≡ r + y [MOD M] := by
    unfold Nat.ModEq; rw [h1, Nat.add_comm y r]
  have h3 := Nat.ModEq.add_right_cancel' y h2
  unfold Nat.ModEq at h3
  rw [h3, Nat.mod_eq_of_lt hr]

/-- The value computed by the reduction circuit. -/
def barrettSpec (n N X : ℕ) : ℕ :=
  let y := (qEst n N X % 2 ^ (n + 1)) * N
  let R := (X % 2 ^ (n + 1) + 2 ^ (n + 1) - y % 2 ^ (n + 1)) % 2 ^ (n + 1)
  (if N ≤ R then (R + 2 ^ (n + 1) - N) % 2 ^ (n + 1) else R) % 2 ^ n

lemma barrettSpec_eq (n N X : ℕ) (hN0 : 0 < N) (hN1 : 2 ^ n ≤ 2 * N) (hN2 : N < 2 ^ n)
    (hX : X < 2 ^ (2 * n)) : barrettSpec n N X = X % N := by
  unfold barrettSpec
  have hq := qEst_lt n N X hN0 hN1 hX
  have h1 := qEst_mul_le n N X hN0
  have h2 := lt_qEst n N X hN0 hX
  have hM2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  simp only [Nat.mod_eq_of_lt hq]
  set q := qEst n N X with hqdef
  obtain ⟨r, hr⟩ : ∃ r, X = q * N + r := ⟨X - q * N, by omega⟩
  have hr2 : r < 2 * N := by omega
  have hrM : r < 2 ^ (n + 1) := by omega
  have hR := mod_sub_aux X (q * N) r (2 ^ (n + 1)) hrM hr
  simp only [hR]
  have hXN : X % N = r % N := by rw [hr, Nat.mul_comm, Nat.mul_add_mod]
  rw [hXN]
  split_ifs with h
  · have e : r + 2 ^ (n + 1) - N = 2 ^ (n + 1) + (r - N) := by omega
    rw [e, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : r - N < 2 ^ (n + 1)),
      Nat.mod_eq_of_lt (by omega : r - N < 2 ^ n), Nat.mod_eq_sub_mod h,
      Nat.mod_eq_of_lt (by omega : r - N < N)]
  · rw [Nat.mod_eq_of_lt (by omega : r < 2 ^ n), Nat.mod_eq_of_lt (by omega : r < N)]

/-- First half of the reduction circuit: the remainder `r = X - q N` modulo `2^(n+1)`. -/
lemma head_circ (n N a1 a2 : ℕ) (hn : 2 ≤ n) (hN0 : 0 < N) (hN1 : 2 ^ n ≤ 2 * N) (hN2 : N < 2 ^ n)
    (h1 : MulC (2 * n) a1) (h2 : MulC (n + 1) a2) :
    NFB (2 * n) (n + 1) (a1 + 0 + a2 + 0 + (n + 1) * (2 * (3 * 2 ^ 3)) + 0)
      (fun X => (X % 2 ^ (n + 1) + 2 ^ (n + 1) - ((qEst n N X % 2 ^ (n + 1)) * N) % 2 ^ (n + 1))
        % 2 ^ (n + 1)) := by
  have hμ : recip n N < 2 ^ (n + 2) := lt_of_le_of_lt (recip_le n N hN0 hN1) (by rw [pow_succ 2 (n+1)]; omega)
  have c1 := NFB.mulConst h1 (2 * n) (n + 2) le_rfl (by omega) (recip n N) hμ
  have c2 := NFB.slice (2 * n + (n + 2)) (2 * n) (n + 1) (by omega)
  have hNb : N < 2 ^ n := hN2
  have c3 := NFB.mulConst h2 (n + 1) n le_rfl (by omega) N hN2
  have cA := (c1.comp c2).comp c3
  have cB := (NFB.id (2 * n)).fan cA
  have cC := NFB.par (NFB.slice (2 * n) 0 (n + 1) (by omega)) (NFB.slice ((n + 1) + n) 0 (n + 1) (by omega))
  have cD := NFB.subNum (n + 1)
  have cE := NFB.slice (n + 1 + 1) 0 (n + 1) (by omega)
  have hall := (((cB.comp cC).comp cD).comp cE)
  refine hall.congr ?_ |>.mono (le_of_eq (by ring))
  intro X hX
  simp only [qEst]
  generalize X * recip n N / 2 ^ (2 * n) % 2 ^ (n + 1) * N = Y
  have hXM : X % 2 ^ (n + 1) < 2 ^ (n + 1) := Nat.mod_lt _ (by positivity)
  rw [pack_mod _ _ _ hX, pack_div _ _ _ hX]
  simp only [pow_zero, Nat.div_one]
  rw [pack_mod _ _ _ hXM, pack_div _ _ _ hXM]

/-- Second half: conditional subtraction of `N` from `r < 2^(n+1)`, keeping `n` bits. -/
lemma tail_circ (n N : ℕ) (hN0 : 0 < N) (hN2 : N < 2 ^ n) :
    NFB (n + 1) n (0 + (0 + 0 + (n + 1) * (2 * (3 * 2 ^ 3))) + 0 + (n + 1) * (2 * (3 * 2 ^ 3)) + 0)
      (fun r => (if N ≤ r then (r + 2 ^ (n + 1) - N) % 2 ^ (n + 1) else r) % 2 ^ n) := by
  have hNM : N < 2 ^ (n + 1) := by rw [pow_succ]; omega
  have F1 := (NFB.id (n + 1)).fan ((NFB.fan (NFB.id (n + 1)) (NFB.const (n + 1) (n + 1) N hNM)).comp
    (NFB.subNum (n + 1)))
  have F2 := NFB.fan (NFB.slice ((n + 1) + (n + 1 + 1)) (2 * (n + 1)) 1 (by omega))
    (NFB.fan (NFB.slice ((n + 1) + (n + 1 + 1)) (n + 1) (n + 1) (by omega))
      (NFB.slice ((n + 1) + (n + 1 + 1)) 0 (n + 1) (by omega)))
  have F3 := NFB.muxNum (n + 1)
  have F4 := NFB.slice (n + 1 + 1) 0 n (by omega)
  have hall := ((F1.comp F2).comp F3).comp F4
  refine hall.congr ?_
  intro r hr
  have hMpos : 0 < 2 ^ (n + 1) := by positivity
  have hD : (r + 2 ^ (n + 1) * N) % 2 ^ (n + 1) + 2 ^ (n + 1) - (r + 2 ^ (n + 1) * N) / 2 ^ (n + 1)
      = r + 2 ^ (n + 1) - N := by rw [pack_mod _ _ _ hr, pack_div _ _ _ hr]
  simp only [hD]
  have e2 : 2 ^ (2 * (n + 1)) = 2 ^ (n + 1) * 2 ^ (n + 1) := by rw [← pow_add]; ring_nf
  have hDb : r + 2 ^ (n + 1) - N < 2 ^ (n + 1) * 2 := by omega
  have hw1 : (r + 2 ^ (n + 1) * (r + 2 ^ (n + 1) - N)) % 2 ^ (n + 1) = r := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  have hw2 : (r + 2 ^ (n + 1) * (r + 2 ^ (n + 1) - N)) / 2 ^ (n + 1) = r + 2 ^ (n + 1) - N := pack_div _ _ _ hr
  simp only [pow_one, pow_zero, Nat.div_one, e2, ← Nat.div_div_eq_div_mul, hw2, hw1]
  have hM2 : 2 ^ (n + 1) = 2 ^ n * 2 := by rw [pow_succ]
  by_cases h : N ≤ r
  · have hD1 : (r + 2 ^ (n + 1) - N) / 2 ^ (n + 1) = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    have hD2 : (r + 2 ^ (n + 1) - N) % 2 ^ (n + 1) = r - N := by
      rw [show r + 2 ^ (n + 1) - N = 2 ^ (n + 1) + (r - N) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
    rw [hD1, hD2, if_pos h]
    simp only [Nat.one_mod]
    have e3 : (1 + 2 * (r - N + 2 ^ (n + 1) * r)) % 2 = 1 := by omega
    have e4 : (1 + 2 * (r - N + 2 ^ (n + 1) * r)) / 2 = r - N + 2 ^ (n + 1) * r := by omega
    rw [e3, e4, if_pos rfl, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : r - N < 2 ^ (n + 1))]
    rw [hM2]; simp [Nat.add_mod]
  · have hD1 : (r + 2 ^ (n + 1) - N) / 2 ^ (n + 1) = 0 := Nat.div_eq_of_lt (by omega)
    have hD2 : (r + 2 ^ (n + 1) - N) % 2 ^ (n + 1) = r + 2 ^ (n + 1) - N := Nat.mod_eq_of_lt (by omega)
    rw [hD1, hD2, if_neg h]
    simp only [Nat.zero_mod, zero_add]
    have e3 : (2 * (r + 2 ^ (n + 1) - N + 2 ^ (n + 1) * r)) % 2 = 0 := by omega
    have e4 : (2 * (r + 2 ^ (n + 1) - N + 2 ^ (n + 1) * r)) / 2 = r + 2 ^ (n + 1) - N + 2 ^ (n + 1) * r := by omega
    rw [e3, e4, if_neg (by omega), pack_div _ _ _ (by omega : r + 2 ^ (n + 1) - N < 2 ^ (n + 1))]
    simp

/-- Reduction modulo the hard-wired `n`-bit modulus `N` of a `2n`-bit number, two multiplications
(of widths `2n` and `n + 1`) and a linear number of further gates. -/
lemma barrett_circ (n N a1 a2 : ℕ) (hn : 2 ≤ n) (hN1 : 2 ^ n ≤ 2 * N) (hN2 : N < 2 ^ n)
    (h1 : MulC (2 * n) a1) (h2 : MulC (n + 1) a2) :
    NFB (2 * n) n (a1 + a2 + 3 * ((n + 1) * (2 * (3 * 2 ^ 3)))) (fun X => X % N) := by
  have hN0 : 0 < N := by
    have : 0 < 2 ^ n := by positivity
    omega
  have hh := head_circ n N a1 a2 hn hN0 hN1 hN2 h1 h2
  have ht := tail_circ n N hN0 hN2
  refine ((hh.comp ht).mono (by omega)).congr ?_
  intro X hX
  exact (barrettSpec_eq n N X hN0 hN1 hN2 hX).symm ▸ rfl

end U10C3b
