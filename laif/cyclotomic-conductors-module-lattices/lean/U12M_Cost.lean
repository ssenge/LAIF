import U12W_Cost

/-!
# Quantum cost of list decoding

The logarithm in the quantum multiplier is the binary digit count of m*.
Euler's product formula bounds the number of levels in terms of φ(c).
-/

namespace U12M
open U12W CycE
set_option maxHeartbeats 800000

def digits (x : ℕ) := Nat.log 2 x + 1

def budget (D M β : ℕ) := 2 ^ (D * digits M ^ 2) * β ^ D

structure Scale (C : ℕ) where
  B : ℕ
  N : ℕ
  J : ℕ
  β : ℕ
  M : ℕ
  levels : ℕ
  F : ℕ
  two : 2 ≤ B
  dim_le : N ≤ B ^ 2
  j_le : J ≤ B
  bits_le : β ≤ B
  m_le : M ≤ B
  levels_le : levels ≤ B ^ 2
  factor_le : F ≤ B ^ C

variable {C : ℕ}

/-- A uniform exponent for all dimensions and input lengths at fixed C. -/
def Poly (f : Scale C → ℕ) : Prop := ∃ D : ℕ, ∀ a, f a ≤ a.B ^ D

theorem Poly.const (n : ℕ) : Poly (C := C) (fun _ => n) := by
  refine ⟨n, fun a => ?_⟩
  have h : n < 2 ^ n := Nat.lt_two_pow_self
  exact h.le.trans (Nat.pow_le_pow_left a.two n)

theorem Poly.add {f g : Scale C → ℕ} (h : Poly f) (k : Poly g) :
    Poly (fun a => f a + g a) := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨e, he⟩ := k
  refine ⟨max d e + 1, fun a => ?_⟩
  have ht := a.two
  have hb : 0 < a.B := by omega
  have hf := (hd a).trans (Nat.pow_le_pow_right hb (le_max_left d e))
  have hg := (he a).trans (Nat.pow_le_pow_right hb (le_max_right d e))
  rw [pow_succ]
  exact (Nat.add_le_add hf hg).trans (by rw [← mul_two]; exact Nat.mul_le_mul_left _ ht)

theorem Poly.mul {f g : Scale C → ℕ} (h : Poly f) (k : Poly g) :
    Poly (fun a => f a * g a) := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨e, he⟩ := k
  refine ⟨d + e, fun a => ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul (hd a) (he a)

theorem Poly.pow {f : Scale C → ℕ} (h : Poly f) (e : ℕ) :
    Poly (fun a => f a ^ e) := by
  obtain ⟨d, hd⟩ := h
  refine ⟨d * e, fun a => ?_⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left (hd a) e

theorem polynomial_uniform (C : ℕ) :
    Poly (fun a : Scale C => polynomial C a.N a.J a.β a.M a.levels a.F) := by
  have n : Poly (fun a : Scale C => a.N) := ⟨2, fun a => a.dim_le⟩
  have j : Poly (fun a : Scale C => a.J) := ⟨1, fun a => by rw [pow_one]; exact a.j_le⟩
  have b : Poly (fun a : Scale C => a.β) := ⟨1, fun a => by rw [pow_one]; exact a.bits_le⟩
  have m' : Poly (fun a : Scale C => a.M) := ⟨1, fun a => by rw [pow_one]; exact a.m_le⟩
  have l : Poly (fun a : Scale C => a.levels) := ⟨2, fun a => a.levels_le⟩
  have f : Poly (fun a : Scale C => a.F) := ⟨C, fun a => a.factor_le⟩
  have one := Poly.const (C := C) 1
  have two := Poly.const (C := C) 2
  have r : Poly (fun a : Scale C => radiusBits C a.N a.J a.β) :=
    (one.add ((j.mul n).mul b)).pow C
  have u : Poly (fun a : Scale C => ambientBits C a.N a.J a.β) :=
    ((Poly.const (C := C) 7).mul n).mul (((b.add r).add n).add j)
  have p : Poly (fun a : Scale C => phiBits C a.N a.J a.β) :=
    ((((n.pow 2).add (n.mul u)).add (n.mul (u.add n))).add
      ((n.mul ((r.add one).add j)).add (n.pow 2)))
  have q : Poly (fun a : Scale C => queryBits C a.N a.J a.β) :=
    (b.add (two.mul (n.pow 2))).add ((two.mul (n.pow 3)).mul (((p.add u).add (two.mul n)).add one))
  have w : Poly (fun a : Scale C => work C a.N a.J a.β) := ((one.add n).add j).add q
  have t := w.pow C
  have g := f.mul t
  have call : Poly (fun a : Scale C => callBound C a.N a.J a.β a.F) :=
    (t.add g).add ((w.add g).pow C)
  exact ((((j.add one).mul t).add (l.mul call)).add ((j.mul m').mul t)).add t

def runtime (C c k J β : ℕ) :=
  polynomial C (dim c k) J β (m C c k J) (Nat.log 2 c + 2) (factor true C c k J)

/-- Every odd prime satisfies p ≤ (p-1)². Only two contributes a factor of two. -/
theorem conductor_le (c : ℕ) : c ≤ 2 * c.totient ^ 2 := by
  let a := c / ∏ p ∈ c.primeFactors, p
  let b := ∏ p ∈ c.primeFactors, (p - 1)
  have hp : (∏ p ∈ c.primeFactors, p) ≤
      ∏ p ∈ c.primeFactors, (if p = 2 then 2 else 1) * (p - 1) ^ 2 := by
    apply Finset.prod_le_prod'
    intro p h
    have h2 := (Nat.prime_of_mem_primeFactors h).two_le
    by_cases he : p = 2
    · subst p
      decide
    · rw [if_neg he, one_mul]
      have h3 : 2 ≤ p - 1 := by omega
      have h4 : p - 1 + 1 = p := by omega
      nlinarith [Nat.mul_le_mul_right (p - 1) h3]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' _ 2 (fun _ => (2 : ℕ)), Finset.prod_pow] at hp
  have hprod : (∏ p ∈ c.primeFactors, p) ≤ 2 * b ^ 2 :=
    hp.trans (Nat.mul_le_mul_right _ (by split <;> decide))
  have ha : a ≤ a ^ 2 := by
    rcases Nat.eq_zero_or_pos a with ha | ha
    · simp [ha]
    · rw [sq]
      exact Nat.le_mul_of_pos_left _ ha
  have ht : c.totient = a * b := Nat.totient_eq_div_primeFactors_mul c
  calc
    c = a * ∏ p ∈ c.primeFactors, p := (Nat.div_mul_cancel (Nat.prod_primeFactors_dvd c)).symm
    _ ≤ a ^ 2 * (2 * b ^ 2) := Nat.mul_le_mul ha hprod
    _ = 2 * c.totient ^ 2 := by rw [ht]; ring

/-- The exponent D depends only on the primitive exponent C. -/
theorem uniform_cost (C : ℕ) (hC : 1 ≤ C) :
    ∃ D : ℕ, ∀ c k J β : ℕ, 3 ≤ c → 1 ≤ β → J + 1 ≤ 2 * kstar k c J →
      runtime C c k J β ≤ budget D (m C c k J) β := by
  obtain ⟨D, hD⟩ := polynomial_uniform C
  refine ⟨D, ?_⟩
  intro c k J β hc hβ hj
  let M := m C c k J
  let K := kstar k c J
  have hn := CycG.two_le_totient c hc
  have hr : 2 ≤ bigP c := bigP_ge_two (by omega)
  have hm : 2 * c.totient ≤ M :=
    CycB.two_n_le_mStar C c.totient K (bigP c) (by omega) hC (by omega)
  have hmp : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hk : 2 * K ≤ M := by
    have hlog : 2 * (K : ℝ) ≤ Real.log M :=
      CycG.two_kstar_le_log C c.totient K (bigP c) hC hn hr
    have : 2 * (K : ℝ) ≤ M := by linarith [Real.log_le_sub_one_of_pos hmp]
    exact_mod_cast this
  let B := 2 ^ (digits M ^ 2) * β
  have hb : 1 ≤ β := hβ
  have hM : M ≤ B := by
    have hd : 1 ≤ digits M := Nat.succ_pos _
    have hs : digits M ≤ digits M ^ 2 := by nlinarith
    exact ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) M).le.trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) hs)).trans (Nat.le_mul_of_pos_right _ hb)
  have hB : 2 ≤ B := by omega
  have hbits : β ≤ B := Nat.le_mul_of_pos_left _ (by positivity)
  have hdim : dim c k ≤ B ^ 2 := by
    have hK : k + 1 ≤ K := le_max_left _ _
    rw [sq]
    exact Nat.mul_le_mul (by omega : k + 1 ≤ B) (by omega : c.totient ≤ B)
  have hl : Nat.log 2 c + 2 ≤ B ^ 2 := by
    have hs : (2 * c.totient) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left (hm.trans hM) 2
    have hlog := Nat.log_le_self 2 c
    nlinarith [conductor_le c]
  have hf : factor true C c k J ≤ B ^ C := by
    change 2 ^ (C * digits M ^ 2) ≤ (2 ^ (digits M ^ 2) * β) ^ C
    rw [Nat.mul_comm C, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hb) C
  have hJ : J ≤ B := by change J + 1 ≤ 2 * K at hj; omega
  let a : Scale C := ⟨B, dim c k, J, β, M, Nat.log 2 c + 2, factor true C c k J,
    hB, hdim, hJ, hbits, hM, hl, hf⟩
  have he : B ^ D = budget D M β := by
    unfold B budget
    rw [mul_pow, ← pow_mul, Nat.mul_comm (digits M ^ 2) D]
  exact (hD a).trans he.le

end U12M
