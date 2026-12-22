import Mathlib
import U03W5_Red

/-!
# Shift-and-add multiplication modulo `p`

The product `x * y mod p` is formed by rounds `R ↦ (2 R + x_i * y) mod p`, most significant bit of `x` first. A round
adds the masked `y` to the shifted register and then subtracts `2 p` and `p` conditionally.
-/

namespace U03W5
open Targets U03M3

/-! ### Number lemmas -/

theorem nb_testBit_val (n k : ℕ) : nb (fun j => n.testBit j) k = n % 2 ^ k := by
  induction k with
  | zero => simp [nb, Nat.mod_one]
  | succ k ih =>
    rw [nb_succ, ih, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    have : n / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by norm_num)
    rcases (by omega : n / 2 ^ k % 2 = 0 ∨ n / 2 ^ k % 2 = 1) with h | h <;> simp [h] <;> ring

theorem nb_top (f : ℕ → Bool) (n : ℕ) (h : nb f (n + 1) < 2 ^ n) : nb f (n + 1) = nb f n := by
  rw [nb_succ] at h ⊢
  cases hf : f n <;> simp [hf] at h ⊢

theorem nb_ext_zero (f : ℕ → Bool) (n : ℕ) (hf : ∀ j, n ≤ j → f j = false) (k : ℕ) :
    nb f (n + k) = nb f n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, nb_succ, ih, hf (n + k) (by omega)]; simp

theorem nb_and (x : Bool) (y : ℕ → Bool) (n : ℕ) : nb (fun j => x && y j) n = x.toNat * nb y n := by
  cases x <;> simp [nb_false]

theorem add_small (a b : ℕ → Bool) (c0 : Bool) (n : ℕ) (hc : c0 = false)
    (h : nb a n + nb b n < 2 ^ n) : nb (sumb a b c0) n = nb a n + nb b n := by
  have := add_nb a b c0 n
  subst hc
  cases hcar : carry a b false n <;> simp [hcar] at this
  · exact this
  · have := nb_lt (sumb a b false) n; omega

theorem red_mod (p T : ℕ) (hp : 0 < p) (hT : T < 4 * p) :
    (if p ≤ (if 2 * p ≤ T then T - 2 * p else T) then (if 2 * p ≤ T then T - 2 * p else T) - p
      else (if 2 * p ≤ T then T - 2 * p else T)) = T % p := by
  have h := Nat.mod_add_div T p
  have hlt := Nat.mod_lt T hp
  have hq : T / p < 4 := by
    rw [Nat.div_lt_iff_lt_mul hp]; omega
  generalize T / p = q at *
  generalize T % p = r at *
  interval_cases q <;> split_ifs <;> omega

/-! ### Masked copy of `y` -/

/-- Wire `j` holds `x ∧ y_j` for `j < w` and `0` for `w ≤ j < n`. -/
def maskS (xr : ℕ) (yr : ℕ → ℕ) (w : ℕ) : ℕ → List St
  | 0 => []
  | n + 1 => maskS xr yr w n ++ [if n < w then St.and xr (yr n) else St.zero]

theorem maskS_length (xr : ℕ) (yr : ℕ → ℕ) (w n : ℕ) : (maskS xr yr w n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [maskS, ih]

theorem maskS_ok (xr : ℕ) (yr : ℕ → ℕ) (w t n : ℕ) (hx : xr < t) (hy : ∀ j, j < w → yr j < t) :
    OkS t (maskS xr yr w n) := by
  induction n with
  | zero => simp [maskS, OkS]
  | succ n ih =>
    rw [maskS, OkS_append, maskS_length]
    refine ⟨ih, ?_⟩
    by_cases h : n < w
    · simp only [h, ite_true, OkS, St.Ok, and_true]; have := hy n h; omega
    · simp [h, OkS, St.Ok]

theorem maskS_eval (xr : ℕ) (yr : ℕ → ℕ) (w t n : ℕ) (ev0 : ℕ → Bool) (hx : xr < t) (hy : ∀ j, j < w → yr j < t) :
    let ev := evalS ev0 t (maskS xr yr w n)
    (∀ q, q < t → ev q = ev0 q) ∧
    (∀ j, j < n → ev (t + j) = if j < w then (ev0 xr && ev0 (yr j)) else false) := by
  induction n with
  | zero => simp [maskS, evalS]
  | succ n ih =>
    obtain ⟨i1, i2⟩ := ih
    simp only [maskS, evalS_append, maskS_length]
    set evn := evalS ev0 t (maskS xr yr w n) with hevn
    have key : evalS evn (t + n) [if n < w then St.and xr (yr n) else St.zero] = Function.update evn (t + n)
        (if n < w then (ev0 xr && ev0 (yr n)) else false) := by
      by_cases h : n < w
      · have := hy n h
        simp [h, evalS, St.val, i1 _ hx, i1 _ this]
      · simp [h, evalS, St.val]
    rw [key]
    refine ⟨fun q hq => ?_, fun j hj => ?_⟩
    · rw [Function.update_of_ne (by omega), i1 q hq]
    · by_cases hjn : j = n
      · subst hjn; simp
      · rw [Function.update_of_ne (by omega)]; exact i2 j (by omega)

/-! ### One round -/

/-- One round `R ↦ (2 R + x * y) mod p` on registers of `w + 2` bits. -/
def roundS (Z0 one : ℕ) (K2 K1 : ℕ → ℕ) (w : ℕ) (xr : ℕ) (yr : ℕ → ℕ) (R : ℕ → ℕ) (t : ℕ) : List St :=
  maskS xr yr w (w + 2) ++
  addS (fun j => if j = 0 then Z0 else R (j - 1)) (fun j => t + j) Z0 (t + (w + 2)) (w + 2) ++
  condSubS (fun j => t + (w + 2) + 5 * j + 1) K2 one (t + 6 * (w + 2)) (w + 2) ++
  condSubS (condOut (t + 6 * (w + 2)) (w + 2)) K1 one (t + 14 * (w + 2)) (w + 2)

/-- Output register of a round. -/
def roundOut (w t : ℕ) : ℕ → ℕ := condOut (t + 14 * (w + 2)) (w + 2)

theorem roundS_length (Z0 one : ℕ) (K2 K1 : ℕ → ℕ) (w : ℕ) (xr : ℕ) (yr : ℕ → ℕ) (R : ℕ → ℕ) (t : ℕ) :
    (roundS Z0 one K2 K1 w xr yr R t).length = 22 * (w + 2) := by
  simp only [roundS, List.length_append, maskS_length, addS_length, condSubS_length]; ring

/-- Hypotheses on the wires read by a round. -/
structure RoundRefs (Z0 one : ℕ) (K2 K1 : ℕ → ℕ) (w xr : ℕ) (yr R : ℕ → ℕ) (t : ℕ) : Prop where
  z : Z0 < t
  o : one < t
  k2 : ∀ j, j < w + 2 → K2 j < t
  k1 : ∀ j, j < w + 2 → K1 j < t
  x : xr < t
  y : ∀ j, j < w → yr j < t
  r : ∀ j, j < w + 2 → R j < t

theorem roundS_ok {Z0 one : ℕ} {K2 K1 : ℕ → ℕ} {w xr : ℕ} {yr R : ℕ → ℕ} {t : ℕ}
    (h : RoundRefs Z0 one K2 K1 w xr yr R t) : OkS t (roundS Z0 one K2 K1 w xr yr R t) := by
  unfold roundS
  simp only [OkS_append, List.length_append, maskS_length, addS_length, condSubS_length]
  refine ⟨⟨⟨maskS_ok xr yr w t _ h.x h.y, ?_⟩, ?_⟩, ?_⟩
  · apply addS_ok
    · intro j hj; split_ifs
      · have := h.z; omega
      · have := h.r (j - 1) (by omega); omega
    · intro j hj; omega
    · have := h.z; omega
  · have e : t + ((w + 2) + 5 * (w + 2)) = t + 6 * (w + 2) := by ring
    rw [e]
    apply condSubS_ok
    · intro j hj; omega
    · intro j hj; have := h.k2 j hj; omega
    · have := h.o; omega
  · have e : t + ((w + 2) + 5 * (w + 2) + 8 * (w + 2)) = t + 14 * (w + 2) := by ring
    rw [e]
    apply condSubS_ok
    · intro j hj; unfold condOut; omega
    · intro j hj; have := h.k1 j hj; omega
    · have := h.o; omega

theorem roundS_spec {Z0 one : ℕ} {K2 K1 : ℕ → ℕ} {w xr : ℕ} {yr R : ℕ → ℕ} {t : ℕ} (p : ℕ) (ev0 : ℕ → Bool)
    (h : RoundRefs Z0 one K2 K1 w xr yr R t) (hp0 : 0 < p) (hp1 : p < 2 ^ w) (hp2 : 2 ^ w ≤ 2 * p)
    (hz : ev0 Z0 = false) (ho : ev0 one = true)
    (hk2 : nb (fun j => ev0 (K2 j)) (w + 2) + 2 * p + 1 = 2 ^ (w + 2))
    (hk1 : nb (fun j => ev0 (K1 j)) (w + 2) + p + 1 = 2 ^ (w + 2))
    (hR : nb (fun j => ev0 (R j)) (w + 2) < p) :
    let ev := evalS ev0 t (roundS Z0 one K2 K1 w xr yr R t)
    (∀ q, q < t → ev q = ev0 q) ∧
    nb (fun j => ev (roundOut w t j)) (w + 2) =
      (2 * nb (fun j => ev0 (R j)) (w + 2) + (ev0 xr).toNat * nb (fun j => ev0 (yr j)) w) % p := by
  intro ev
  -- stage 1: mask
  obtain ⟨m1, m2⟩ := maskS_eval xr yr w t (w + 2) ev0 h.x h.y
  set ev1 := evalS ev0 t (maskS xr yr w (w + 2)) with hev1
  -- stage 2: addition
  have hAr : ∀ j, j < w + 2 → (fun j => if j = 0 then Z0 else R (j - 1)) j < t + (w + 2) := by
    intro j hj; simp only; split_ifs
    · have := h.z; omega
    · have := h.r (j - 1) (by omega); omega
  have hBr : ∀ j, j < w + 2 → (fun j => t + j) j < t + (w + 2) := by intro j hj; simp only; omega
  obtain ⟨a1, a2, a3⟩ := addS_eval (fun j => if j = 0 then Z0 else R (j - 1)) (fun j => t + j) Z0 (t + (w + 2)) ev1
    (w + 2) hAr hBr (by have := h.z; omega)
  set ev2 := evalS ev1 (t + (w + 2)) (addS (fun j => if j = 0 then Z0 else R (j - 1)) (fun j => t + j) Z0
    (t + (w + 2)) (w + 2)) with hev2
  -- stage 3: first conditional subtraction
  have hT1 : ∀ j, j < w + 2 → (fun j => t + (w + 2) + 5 * j + 1) j < t + 6 * (w + 2) := by
    intro j hj; simp only; omega
  have hK2 : ∀ j, j < w + 2 → K2 j < t + 6 * (w + 2) := by intro j hj; have := h.k2 j hj; omega
  have ho3 : one < t + 6 * (w + 2) := by have := h.o; omega
  have hz1 : ev1 Z0 = false := by rw [m1 _ h.z, hz]
  have hK2' : nb (fun j => ev2 (K2 j)) (w + 2) + 2 * p + 1 = 2 ^ (w + 2) := by
    rw [← hk2]
    congr 2
    apply nb_congr; intro j hj
    rw [a1 _ (by have := h.k2 j hj; omega), m1 _ (h.k2 j hj)]
  have hone2 : ev2 one = true := by rw [a1 _ (by have := h.o; omega), m1 _ h.o, ho]
  obtain ⟨c1, c2⟩ := condSubS_spec (fun j => t + (w + 2) + 5 * j + 1) K2 one (t + 6 * (w + 2)) (w + 2) (2 * p) ev2
    hT1 hK2 ho3 hone2 hK2'
  set ev3 := evalS ev2 (t + 6 * (w + 2)) (condSubS (fun j => t + (w + 2) + 5 * j + 1) K2 one (t + 6 * (w + 2))
    (w + 2)) with hev3
  -- stage 4: second conditional subtraction
  have hT2 : ∀ j, j < w + 2 → (condOut (t + 6 * (w + 2)) (w + 2)) j < t + 14 * (w + 2) := by
    intro j hj; unfold condOut; omega
  have hK1 : ∀ j, j < w + 2 → K1 j < t + 14 * (w + 2) := by intro j hj; have := h.k1 j hj; omega
  have ho4 : one < t + 14 * (w + 2) := by have := h.o; omega
  have hK1' : nb (fun j => ev3 (K1 j)) (w + 2) + p + 1 = 2 ^ (w + 2) := by
    rw [← hk1]
    congr 2
    apply nb_congr; intro j hj
    rw [c1 _ (by have := h.k1 j hj; omega), a1 _ (by have := h.k1 j hj; omega), m1 _ (h.k1 j hj)]
  have hone3 : ev3 one = true := by
    rw [c1 _ (by have := h.o; omega), hone2]
  obtain ⟨d1, d2⟩ := condSubS_spec (condOut (t + 6 * (w + 2)) (w + 2)) K1 one (t + 14 * (w + 2)) (w + 2) p ev3
    hT2 hK1 ho4 hone3 hK1'
  have hev : ev = evalS ev3 (t + 14 * (w + 2)) (condSubS (condOut (t + 6 * (w + 2)) (w + 2)) K1 one
      (t + 14 * (w + 2)) (w + 2)) := by
    simp only [ev, roundS, evalS_append, List.length_append, maskS_length, addS_length, condSubS_length]
    have e1 : t + (w + 2 + 5 * (w + 2)) = t + 6 * (w + 2) := by ring
    have e2 : t + (w + 2 + 5 * (w + 2) + 8 * (w + 2)) = t + 14 * (w + 2) := by ring
    rw [e1, e2]
  rw [← hev] at d1 d2
  refine ⟨fun q hq => ?_, ?_⟩
  · rw [d1 q (by omega), c1 q (by omega), a1 q (by omega), m1 q hq]
  · -- numeric part
    show nb (fun j => ev (condOut (t + 14 * (w + 2)) (w + 2) j)) (w + 2) = _
    rw [d2, c2]
    set Rv := nb (fun j => ev0 (R j)) (w + 2) with hRv
    set Y := nb (fun j => ev0 (yr j)) w with hY
    have hA : nb (fun j => ev1 ((fun j => if j = 0 then Z0 else R (j - 1)) j)) (w + 2) = 2 * Rv := by
      have e : nb (fun j => ev1 ((fun j => if j = 0 then Z0 else R (j - 1)) j)) (w + 2) =
          nb (fun j => if j = 0 then ev0 Z0 else ev0 (R (j - 1))) (w + 2) := by
        apply nb_congr; intro j hj
        simp only
        split_ifs
        · exact m1 _ h.z
        · exact m1 _ (by have := h.r (j - 1) (by omega); omega)
      rw [e, nb_succ']
      simp only [if_true, hz]
      have e2 : nb (fun j => if j + 1 = 0 then false else ev0 (R (j + 1 - 1))) (w + 1) =
          nb (fun j => ev0 (R j)) (w + 1) := by
        apply nb_congr; intro j hj; simp
      have hR' : nb (fun j => ev0 (R j)) (w + 1 + 1) < p := hR
      have hpw : 2 ^ w ≤ 2 ^ (w + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have ht := nb_top (fun j => ev0 (R j)) (w + 1) (by omega)
      rw [e2, hRv, show w + 2 = w + 1 + 1 from rfl, ht]
      simp
    have hB : nb (fun j => ev1 ((fun j => t + j) j)) (w + 2) = (ev0 xr).toNat * Y := by
      have e : nb (fun j => ev1 ((fun j => t + j) j)) (w + 2) =
          nb (fun j => if j < w then (ev0 xr && ev0 (yr j)) else false) (w + 2) := by
        apply nb_congr; intro j hj; exact m2 j hj
      rw [e, nb_ext_zero _ w (fun j hj => by simp; omega) 2, ← nb_and]
      apply nb_congr; intro j hj; simp [hj]
    have hYlt : Y < 2 ^ w := nb_lt _ _
    have hxb : (ev0 xr).toNat = 0 ∨ (ev0 xr).toNat = 1 := by cases ev0 xr <;> simp
    have hpow : 2 ^ (w + 2) = 4 * 2 ^ w := by ring
    have hTv : nb (fun j => ev2 (t + (w + 2) + 5 * j + 1)) (w + 2) = 2 * Rv + (ev0 xr).toNat * Y := by
      have e : nb (fun j => ev2 (t + (w + 2) + 5 * j + 1)) (w + 2) =
          nb (sumb (fun j => ev1 ((fun j => if j = 0 then Z0 else R (j - 1)) j))
            (fun j => ev1 ((fun j => t + j) j)) (ev1 Z0)) (w + 2) := by
        apply nb_congr; intro j hj; exact a2 j hj
      rw [e, add_small _ _ _ _ hz1 (by
        rw [hA, hB]
        rcases hxb with hx | hx <;> rw [hx] <;> omega), hA, hB]
    have hlt : 2 * Rv + (ev0 xr).toNat * Y < 4 * p := by
      rcases hxb with hx | hx <;> rw [hx] <;> omega
    rw [hTv]
    exact red_mod p _ hp0 hlt

/-! ### All rounds -/

/-- The value of the register after one round. -/
def stepV (p Y : ℕ) (x : Bool) (R : ℕ) : ℕ := (2 * R + x.toNat * Y) % p

/-- The value of the register after `cnt` rounds, the first one reading bit `w - 1 - i` of `xs`. -/
def iterV (p Y w : ℕ) (xs : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | _, 0, R => R
  | i, cnt + 1, R => iterV p Y w xs (i + 1) cnt (stepV p Y (xs (w - 1 - i)) R)

/-- The rounds: round `i` reads bit `w - 1 - i` of the first register. -/
def roundsS (Z0 one : ℕ) (K2 K1 : ℕ → ℕ) (w : ℕ) (yr : ℕ → ℕ) : ℕ → ℕ → (ℕ → ℕ) → ℕ → List St
  | _, 0, _, _ => []
  | i, cnt + 1, R, t => roundS Z0 one K2 K1 w (w - 1 - i) yr R t ++
      roundsS Z0 one K2 K1 w yr (i + 1) cnt (roundOut w t) (t + 22 * (w + 2))

/-- The register that holds the result of `roundsS`. -/
def roundsOut (w : ℕ) : ℕ → ℕ → (ℕ → ℕ) → ℕ → (ℕ → ℕ)
  | _, 0, R, _ => R
  | i, cnt + 1, _, t => roundsOut w (i + 1) cnt (roundOut w t) (t + 22 * (w + 2))

theorem roundsS_length (Z0 one : ℕ) (K2 K1 : ℕ → ℕ) (w : ℕ) (yr : ℕ → ℕ) (cnt : ℕ) :
    ∀ i R t, (roundsS Z0 one K2 K1 w yr i cnt R t).length = 22 * (w + 2) * cnt := by
  induction cnt with
  | zero => intro i R t; rfl
  | succ cnt ih =>
    intro i R t
    simp only [roundsS, List.length_append, roundS_length, ih]; ring

theorem iterV_congr (p Y w : ℕ) (cnt : ℕ) : ∀ (i R : ℕ) {xs xs' : ℕ → Bool}, i + cnt ≤ w →
    (∀ j, j < w → xs j = xs' j) → iterV p Y w xs i cnt R = iterV p Y w xs' i cnt R := by
  induction cnt with
  | zero => intro i R xs xs' _ _; rfl
  | succ cnt ih =>
    intro i R xs xs' hi h
    simp only [iterV]
    rw [h (w - 1 - i) (by omega)]
    exact ih (i + 1) _ (by omega) h

theorem stepV_lt (p Y : ℕ) (hp : 0 < p) (x : Bool) (R : ℕ) : stepV p Y x R < p := Nat.mod_lt _ hp

theorem roundsOut_lt (w : ℕ) (cnt : ℕ) : ∀ i R t j, j < w + 2 → (∀ j, j < w + 2 → R j < t) →
    roundsOut w i cnt R t j < t + 22 * (w + 2) * cnt ∨ cnt = 0 := by
  induction cnt with
  | zero => intro i R t j _ _; right; rfl
  | succ cnt ih =>
    intro i R t j hj hR
    left
    simp only [roundsOut]
    have hR' : ∀ j, j < w + 2 → roundOut w t j < t + 22 * (w + 2) := by
      intro j hj; unfold roundOut condOut; omega
    rcases ih (i + 1) (roundOut w t) (t + 22 * (w + 2)) j hj hR' with h | h
    · nlinarith
    · subst h; simp; exact hR' j hj

theorem roundsS_spec {Z0 one : ℕ} {K2 K1 : ℕ → ℕ} {w : ℕ} {yr : ℕ → ℕ} (p : ℕ) (hp0 : 0 < p) (hp1 : p < 2 ^ w)
    (hp2 : 2 ^ w ≤ 2 * p) (cnt : ℕ) :
    ∀ (i : ℕ) (R : ℕ → ℕ) (t : ℕ) (ev0 : ℕ → Bool), i + cnt ≤ w →
      Z0 < t → one < t → (∀ j, j < w + 2 → K2 j < t) → (∀ j, j < w + 2 → K1 j < t) → w ≤ t →
      (∀ j, j < w → yr j < t) → (∀ j, j < w + 2 → R j < t) →
      ev0 Z0 = false → ev0 one = true →
      nb (fun j => ev0 (K2 j)) (w + 2) + 2 * p + 1 = 2 ^ (w + 2) →
      nb (fun j => ev0 (K1 j)) (w + 2) + p + 1 = 2 ^ (w + 2) →
      nb (fun j => ev0 (R j)) (w + 2) < p →
      OkS t (roundsS Z0 one K2 K1 w yr i cnt R t) ∧
      (∀ q, q < t → evalS ev0 t (roundsS Z0 one K2 K1 w yr i cnt R t) q = ev0 q) ∧
      nb (fun j => evalS ev0 t (roundsS Z0 one K2 K1 w yr i cnt R t) (roundsOut w i cnt R t j)) (w + 2) =
        iterV p (nb (fun j => ev0 (yr j)) w) w (fun j => ev0 j) i cnt (nb (fun j => ev0 (R j)) (w + 2)) := by
  induction cnt with
  | zero =>
    intro i R t ev0 _ _ _ _ _ _ _ _ _ _ _ _ _
    simp [roundsS, roundsOut, iterV, OkS, evalS]
  | succ cnt ih =>
    intro i R t ev0 hi hZ hO hK2 hK1 hwt hY hR hz ho hk2 hk1 hRv
    have hrefs : RoundRefs Z0 one K2 K1 w (w - 1 - i) yr R t :=
      ⟨hZ, hO, hK2, hK1, by omega, hY, hR⟩
    have hs := roundS_spec p ev0 hrefs hp0 hp1 hp2 hz ho hk2 hk1 hRv
    obtain ⟨s1, s2⟩ := hs
    set ev1 := evalS ev0 t (roundS Z0 one K2 K1 w (w - 1 - i) yr R t) with hev1
    have hR' : ∀ j, j < w + 2 → roundOut w t j < t + 22 * (w + 2) := by
      intro j hj; unfold roundOut condOut; omega
    have hRv' : nb (fun j => ev1 (roundOut w t j)) (w + 2) < p := by
      rw [s2]; exact Nat.mod_lt _ hp0
    obtain ⟨r1, r2, r3⟩ := ih (i + 1) (roundOut w t) (t + 22 * (w + 2)) ev1 (by omega)
      (by omega) (by omega) (fun j hj => by have := hK2 j hj; omega) (fun j hj => by have := hK1 j hj; omega)
      (by omega) (fun j hj => by have := hY j hj; omega) hR'
      (by rw [s1 _ hZ, hz]) (by rw [s1 _ hO, ho])
      (by rw [← hk2]; congr 2; apply nb_congr; intro j hj; exact s1 _ (hK2 j hj))
      (by rw [← hk1]; congr 2; apply nb_congr; intro j hj; exact s1 _ (hK1 j hj)) hRv'
    refine ⟨?_, ?_, ?_⟩
    · simp only [roundsS, OkS_append, roundS_length]
      exact ⟨roundS_ok hrefs, r1⟩
    · intro q hq
      simp only [roundsS, evalS_append, roundS_length]
      rw [r2 q (by omega), s1 q hq]
    · simp only [roundsS, roundsOut, evalS_append, roundS_length]
      rw [r3]
      simp only [iterV]
      have hy : nb (fun j => ev1 (yr j)) w = nb (fun j => ev0 (yr j)) w := by
        apply nb_congr; intro j hj; exact s1 _ (hY j hj)
      have s2' : nb (fun j => ev1 (roundOut w t j)) (w + 2) =
          stepV p (nb (fun j => ev0 (yr j)) w) (ev0 (w - 1 - i)) (nb (fun j => ev0 (R j)) (w + 2)) := s2
      rw [s2', hy]
      exact iterV_congr p _ w cnt (i + 1) _ (by omega) (fun j hj => s1 j (by omega))

end U03W5
