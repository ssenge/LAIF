import Mathlib
import U10C3b_Barrett
import U10C3b_ClMath
/-! A circuit for the repeated squaring `Cl`: product tree, one round, and the chain of rounds. -/
namespace U10C3b

open Finset

lemma NFB.univ (a b : ℕ) (G : ℕ → ℕ) (hG : ∀ v < 2 ^ a, G v < 2 ^ b) :
    NFB a b (b * (3 * 2 ^ a)) G :=
  ⟨HasC.univ a b _ (by intro x hx; simp), hG⟩

lemma NFB.resize (a b : ℕ) : NFB a b 0 (fun v => v % 2 ^ b) := by
  by_cases h : b ≤ a
  · exact (NFB.slice a 0 b (by omega)).congr (fun v hv => by simp)
  · have hab : a ≤ b := by omega
    refine ⟨(NF.zext a b hab).congr (fun v hv => ?_), fun v _ => Nat.mod_lt _ (by positivity)⟩
    exact (Nat.mod_eq_of_lt (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) hab))).symm

/-- The `i`-th selected word: `a i` if bit `i` of the block is set, else `1`; padding words are `1`. -/
def wordv (a : ℕ → ℕ) (d off B : ℕ) : ℕ := if off < d then (if B / 2 ^ off % 2 = 1 then a off else 1) else 1

lemma word_circ (a : ℕ → ℕ) (d w off : ℕ) (hw : 1 ≤ w) (ha : ∀ i < d, a i < 2 ^ w) :
    NFB d w (w * (3 * 2 ^ 1)) (wordv a d off) := by
  have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  by_cases h : off < d
  · have c1 := NFB.slice d off 1 (by omega)
    have c2 := NFB.univ 1 w (fun b => if b = 1 then a off else 1) (by
      intro v hv
      split_ifs
      · exact ha off h
      · exact h1)
    have := (c1.comp c2).mono (le_of_eq (by ring) : 0 + w * (3 * 2 ^ 1) ≤ w * (3 * 2 ^ 1))
    refine this.congr ?_
    intro B hB
    simp [wordv, h]
  · exact (NFB.const d w 1 h1).mono (Nat.zero_le _) |>.congr (fun B hB => by simp [wordv, h])

/-- Cost of the multiplications of a product tree with `2^h` leaf words of width `w`. -/
def treeS (Mh : ℕ → ℕ) (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | h + 1 => 2 * treeS Mh w h + Mh (w * 2 ^ h)

lemma tree_circ (Mh : ℕ → ℕ) (hM : ∀ k, 1 ≤ k → MulC k (Mh k)) (a : ℕ → ℕ) (d w : ℕ) (hw : 1 ≤ w)
    (ha : ∀ i < d, a i < 2 ^ w) : ∀ (h off : ℕ),
    NFB d (w * 2 ^ h) (2 ^ h * (w * (3 * 2 ^ 1)) + treeS Mh w h)
      (fun B => ∏ j ∈ range (2 ^ h), wordv a d (off + j) B) := by
  intro h
  induction h with
  | zero =>
    intro off
    have := word_circ a d w off hw ha
    simpa [treeS] using this
  | succ h ih =>
    intro off
    have hA := ih off
    have hB := ih (off + 2 ^ h)
    have hF := hA.fan hB
    have hpos : 1 ≤ w * 2 ^ h := Nat.mul_pos (by omega) (by positivity)
    have hP := NFB.mulPair (hM _ hpos) (w * 2 ^ h) (w * 2 ^ h) le_rfl le_rfl
    have hall := hF.comp hP
    have e : w * 2 ^ (h + 1) = w * 2 ^ h + w * 2 ^ h := by ring
    rw [e]
    refine (hall.mono (le_of_eq (by simp only [treeS]; ring))).congr ?_
    intro B hv
    have hA' := hA.2 B hv
    show ((_ + 2 ^ (w * 2 ^ h) * _) % 2 ^ (w * 2 ^ h)) * ((_ + 2 ^ (w * 2 ^ h) * _) / 2 ^ (w * 2 ^ h)) = _
    rw [pack_mod _ _ _ hA', pack_div _ _ _ hA', pow_succ, mul_two, Finset.prod_range_add]
    simp only [add_assoc]

lemma tree_eq_Pw (a : ℕ → ℕ) (d h : ℕ) (hd : d ≤ 2 ^ h) (B : ℕ) :
    ∏ j ∈ range (2 ^ h), wordv a d (0 + j) B = Pw a d B := by
  have h1 : ∏ j ∈ range d, wordv a d (0 + j) B = ∏ j ∈ range (2 ^ h), wordv a d (0 + j) B := by
    apply Finset.prod_subset (Finset.range_subset_range.2 hd)
    intro j _ hj
    simp only [Finset.mem_range] at hj
    simp [wordv]
    intro hh; omega
  rw [← h1]
  unfold Pw
  apply Finset.prod_congr rfl
  intro j hj
  simp only [Finset.mem_range] at hj
  simp [wordv, hj]

lemma Pw_le (a : ℕ → ℕ) (d w B : ℕ) (hw : 1 ≤ w) (ha : ∀ i < d, a i < 2 ^ w) :
    Pw a d B ≤ 2 ^ (w * d) := by
  unfold Pw
  calc ∏ i ∈ range d, (if B / 2 ^ i % 2 = 1 then a i else 1) ≤ ∏ i ∈ range d, 2 ^ w := by
        apply Finset.prod_le_prod'
        intro i hi
        simp only [Finset.mem_range] at hi
        split_ifs
        · exact (ha i hi).le
        · exact Nat.one_le_two_pow
    _ = 2 ^ (w * d) := by rw [Finset.prod_const, Finset.card_range, ← pow_mul]

/-- The circuit for the product `Pw`, in `n` bits. -/
lemma Ptree_circ (Mh : ℕ → ℕ) (hM : ∀ k, 1 ≤ k → MulC k (Mh k)) (a : ℕ → ℕ) (d w n h : ℕ) (hw : 1 ≤ w)
    (ha : ∀ i < d, a i < 2 ^ w) (hd : d ≤ 2 ^ h) (hn : w * d + 1 ≤ n) :
    NFB d n (2 ^ h * (w * (3 * 2 ^ 1)) + treeS Mh w h) (fun B => Pw a d B) := by
  have t := tree_circ Mh hM a d w hw ha h 0
  have r := NFB.resize (w * 2 ^ h) n
  refine ((t.comp r).mono (by omega)).congr ?_
  intro B hv
  have h1 := t.2 B hv
  have e := tree_eq_Pw a d h hd B
  have hle := Pw_le a d w B hw ha
  have hlt : Pw a d B < 2 ^ n := by
    calc Pw a d B ≤ 2 ^ (w * d) := hle
      _ < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) (by omega)
  show (∏ j ∈ range (2 ^ h), wordv a d (0 + j) B) % 2 ^ n = _
  rw [e, Nat.mod_eq_of_lt hlt]

/-- Data of the repeated-squaring circuit: a multiplier size function `Mh`, the modulus `N` of `n` bits,
the bases `a i < 2^w`, `d` bases, and `h` with `d ≤ 2^h` leaves in the product tree. -/
structure ClData where
  Mh : ℕ → ℕ
  hM : ∀ k, 1 ≤ k → MulC k (Mh k)
  N : ℕ
  a : ℕ → ℕ
  d : ℕ
  w : ℕ
  n : ℕ
  h : ℕ
  hw : 1 ≤ w
  ha : ∀ i < d, a i < 2 ^ w
  hd : d ≤ 2 ^ h
  hn : w * d + 1 ≤ n
  hn2 : 2 ≤ n
  hN1 : 2 ^ n ≤ 2 * N
  hN2 : N < 2 ^ n

namespace ClData

/-- Gates of one reduction modulo `N`. -/
def red (D : ClData) : ℕ := D.Mh (2 * D.n) + D.Mh (D.n + 1) + 3 * ((D.n + 1) * (2 * (3 * 2 ^ 3)))

/-- Gates of the selection and the product tree. -/
def treeSize (D : ClData) : ℕ := 2 ^ D.h * (D.w * (3 * 2 ^ 1)) + treeS D.Mh D.w D.h

/-- Gates of one round. -/
def roundS (D : ClData) : ℕ := (D.Mh D.n + D.red + D.treeSize) + D.Mh D.n + D.red

lemma hN0 (D : ClData) : 0 < D.N := by
  have : 0 < 2 ^ D.n := by positivity
  have := D.hN1
  omega

lemma n1 (D : ClData) : 1 ≤ D.n := by have := D.hn2; omega

lemma barrett' (D : ClData) : NFB (D.n + D.n) D.n D.red (fun X => X % D.N) := by
  have := barrett_circ D.n D.N (D.Mh (2 * D.n)) (D.Mh (D.n + 1)) D.hn2 D.hN1 D.hN2
    (D.hM _ (by have := D.n1; omega)) (D.hM _ (by omega))
  rw [← two_mul]
  exact this

lemma round_circ (D : ClData) :
    NFB (D.n + D.d) D.n D.roundS (fun v => rnd D.N D.a D.d (v % 2 ^ D.n) (v / 2 ^ D.n)) := by
  have hSq := (NFB.sq (D.hM D.n D.n1)).comp D.barrett'
  have hP := Ptree_circ D.Mh D.hM D.a D.d D.w D.n D.h D.hw D.ha D.hd D.hn
  have hPar := hSq.par hP
  have hMp := NFB.mulPair (D.hM D.n D.n1) D.n D.n le_rfl le_rfl
  have hall := (hPar.comp hMp).comp D.barrett'
  refine (hall.mono (le_of_eq (by unfold roundS treeSize; ring))).congr ?_
  intro v hv
  have hdv : v / 2 ^ D.n < 2 ^ D.d := by
    apply Nat.div_lt_of_lt_mul; rw [← pow_add]; exact hv
  have h1 : (v % 2 ^ D.n * (v % 2 ^ D.n)) % D.N < 2 ^ D.n :=
    lt_trans (Nat.mod_lt _ D.hN0) D.hN2
  have h2 := hP.2 _ hdv
  show ((((v % 2 ^ D.n * (v % 2 ^ D.n)) % D.N + 2 ^ D.n * Pw D.a D.d (v / 2 ^ D.n)) % 2 ^ D.n) *
      (((v % 2 ^ D.n * (v % 2 ^ D.n)) % D.N + 2 ^ D.n * Pw D.a D.d (v / 2 ^ D.n)) / 2 ^ D.n)) % D.N = _
  rw [pack_mod _ _ _ h1, pack_div _ _ _ h1]
  rfl

lemma chain_circ (D : ClData) (m : ℕ) :
    NFB (D.n + m * D.d) D.n (m * D.roundS)
      (fun v => clNum D.N D.a D.d m (v % 2 ^ D.n) (v / 2 ^ D.n)) := by
  induction m with
  | zero =>
    have e : D.n + 0 * D.d = D.n := by ring
    rw [e]
    refine ((NFB.id D.n).mono (Nat.zero_le _)).congr ?_
    intro v hv
    simp [clNum, Nat.mod_eq_of_lt hv]
  | succ m ih =>
    have hp := D.round_circ.par (NFB.id (m * D.d))
    have hc := hp.comp ih
    have e : D.n + (m + 1) * D.d = (D.n + D.d) + m * D.d := by ring
    rw [e]
    refine (hc.mono (le_of_eq (by ring))).congr ?_
    intro v hv
    have hG : rnd D.N D.a D.d (v % 2 ^ (D.n + D.d) % 2 ^ D.n) (v % 2 ^ (D.n + D.d) / 2 ^ D.n) < 2 ^ D.n :=
      lt_trans (rnd_lt _ _ _ _ _ D.hN0) D.hN2
    show clNum D.N D.a D.d m ((rnd D.N D.a D.d (v % 2 ^ (D.n + D.d) % 2 ^ D.n) (v % 2 ^ (D.n + D.d) / 2 ^ D.n)
        + 2 ^ D.n * (v / 2 ^ (D.n + D.d))) % 2 ^ D.n)
      ((rnd D.N D.a D.d (v % 2 ^ (D.n + D.d) % 2 ^ D.n) (v % 2 ^ (D.n + D.d) / 2 ^ D.n)
        + 2 ^ D.n * (v / 2 ^ (D.n + D.d))) / 2 ^ D.n) = _
    rw [pack_mod _ _ _ hG, pack_div _ _ _ hG]
    have e1 : v % 2 ^ (D.n + D.d) % 2 ^ D.n = v % 2 ^ D.n :=
      Nat.mod_mod_of_dvd v (pow_dvd_pow 2 (by omega))
    have e2 : v % 2 ^ (D.n + D.d) / 2 ^ D.n = v / 2 ^ D.n % 2 ^ D.d := by
      rw [pow_add, Nat.mod_mul_right_div_self]
    have e3 : v / 2 ^ (D.n + D.d) = v / 2 ^ D.n / 2 ^ D.d := by
      rw [pow_add, Nat.div_div_eq_div_mul]
    rw [e1, e2, e3]
    rfl

/-- The circuit for the repeated squaring on the `m * d` bits of the exponent register. -/
lemma cl_circ (D : ClData) (m : ℕ) :
    NFB (m * D.d) D.n (m * D.roundS) (fun R => clNum D.N D.a D.d m 1 R) := by
  have h1 : 1 < 2 ^ D.n := Nat.one_lt_two_pow (by have := D.n1; omega)
  have hf := (NFB.const (m * D.d) D.n 1 h1).fan (NFB.id (m * D.d))
  have hc := hf.comp (D.chain_circ m)
  refine (hc.mono (le_of_eq (by ring))).congr ?_
  intro v hv
  show clNum D.N D.a D.d m ((1 + 2 ^ D.n * v) % 2 ^ D.n) ((1 + 2 ^ D.n * v) / 2 ^ D.n) = _
  rw [pack_mod _ _ _ h1, pack_div _ _ _ h1]

end ClData

end U10C3b
