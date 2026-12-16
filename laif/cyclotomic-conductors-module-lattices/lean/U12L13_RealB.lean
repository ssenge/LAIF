import Mathlib
import U12L13_Real
import CycC

/-!
# Real estimates for the invertibility probability in Lemma 13(b)
-/

open Finset

namespace U12L13

/-- Weierstrass product inequality. -/
theorem one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (a : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ a i)
    (h1 : ∀ i ∈ s, a i ≤ 1) : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have ih' := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hj0 := h0 j (Finset.mem_insert_self _ _)
    have hj1 := h1 j (Finset.mem_insert_self _ _)
    have hP : 0 ≤ ∏ i ∈ s, (1 - a i) := Finset.prod_nonneg (fun i hi => by
      have := h1 i (Finset.mem_insert_of_mem hi); linarith)
    have hsum : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    nlinarith

lemma geom_Icc (y : ℝ) (d : ℕ) : (∑ l ∈ Icc 1 d, y ^ l) * (1 - y) = y - y ^ (d + 1) := by
  induction d with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), add_mul, ih]; ring

lemma sum_geom_le (N : ℕ) (hN : 2 ≤ N) (d : ℕ) :
    ∑ l ∈ Icc 1 d, (1 / (N:ℝ)) ^ l ≤ 1 / ((N:ℝ) - 1) := by
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  set y : ℝ := 1 / N with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y < 1 := by rw [hy, div_lt_one (by linarith)]; linarith
  have h1 := geom_Icc y d
  have hyN : y / (1 - y) = 1 / ((N:ℝ) - 1) := by
    rw [hy]; field_simp
  have hpos : 0 < 1 - y := by linarith
  have : ∑ l ∈ Icc 1 d, y ^ l ≤ y / (1 - y) := by
    rw [le_div_iff₀ hpos, h1]; linarith [pow_pos hy0 (d + 1)]
  rwa [hyN] at this

lemma Q_low_big (N : ℕ) (hN : 2 ≤ N) (d : ℕ) :
    1 - 1 / ((N:ℝ) - 1) ≤ ∏ l ∈ Icc 1 d, (1 - 1 / (N:ℝ) ^ l) := by
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have h := one_sub_sum_le_prod (Icc 1 d) (fun l => 1 / (N:ℝ) ^ l)
    (fun l _ => by positivity)
    (fun l hl => by
      have : (1:ℝ) ≤ (N:ℝ) ^ l := one_le_pow₀ (by linarith)
      rw [div_le_one (by linarith)]; exact this)
  have hs := sum_geom_le N hN d
  simp only [one_div, inv_pow] at h hs ⊢
  have : ∑ l ∈ Icc 1 d, ((N:ℝ) ^ l)⁻¹ = ∑ l ∈ Icc 1 d, ((N:ℝ)⁻¹) ^ l := by
    apply Finset.sum_congr rfl; intro l _; rw [inv_pow]
  linarith

lemma Q_low_small (N : ℕ) (hN : 2 ≤ N) (d : ℕ) :
    Real.exp (-4 / (N:ℝ)) ≤ ∏ l ∈ Icc 1 d, (1 - 1 / (N:ℝ) ^ l) := by
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  set y : ℝ := 1 / N with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hN'
  have hfac : ∀ l ∈ Icc 1 d, Real.exp (-(2 * y ^ l)) ≤ 1 - 1 / (N:ℝ) ^ l := by
    intro l hl
    have hl1 : 1 ≤ l := (Finset.mem_Icc.1 hl).1
    have hyl : y ^ l ≤ 1 / 2 := (pow_le_of_le_one hy0.le (by linarith) (by omega)).trans hy1
    have hyl0 : 0 ≤ y ^ l := by positivity
    have := inv_one_sub_le_exp (y ^ l) hyl0 hyl
    have h1 : 1 / (N:ℝ) ^ l = y ^ l := by rw [hy, one_div, one_div, inv_pow]
    rw [h1, Real.exp_neg]
    have hp : 0 < 1 - y ^ l := by linarith
    rw [inv_le_comm₀ (Real.exp_pos _) hp]
    exact this
  calc Real.exp (-4 / (N:ℝ)) ≤ Real.exp (-(2 * ∑ l ∈ Icc 1 d, y ^ l)) := by
        apply Real.exp_le_exp.2
        have := sum_geom_le N hN d
        have hyN : 1 / ((N:ℝ) - 1) ≤ 2 / N := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
        have : ∑ l ∈ Icc 1 d, y ^ l ≤ 2 / N := by linarith
        have : -4 / (N:ℝ) = -(2 * (2 / N)) := by ring
        rw [this]; linarith
    _ = ∏ l ∈ Icc 1 d, Real.exp (-(2 * y ^ l)) := by
        rw [← Real.exp_sum]; congr 1
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    _ ≤ _ := Finset.prod_le_prod₀ (fun l _ => (Real.exp_pos _).le) hfac

lemma half_factor_nonneg (k : ℕ) (hk : 1 ≤ k) : 0 ≤ 1 - 1 / (2 * (k:ℝ)) := by
  have : (1:ℝ) ≤ k := by exact_mod_cast hk
  have : 1 / (2 * (k:ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  linarith

theorem prod_dist_ge (K : Finset ℕ) (hK : ∀ k ∈ K, 1 ≤ k) :
    ∏ i ∈ Icc 1 K.card, (1 - 1 / (2 * (i:ℝ))) ≤ ∏ k ∈ K, (1 - 1 / (2 * (k:ℝ))) := by
  induction' hn : K.card using Nat.strong_induction_on with n ih generalizing K
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp at hn; subst hn; simp
  · set m := K.max' hne with hm
    have hmK : m ∈ K := K.max'_mem hne
    have hcard : K.card ≤ m := by
      have : K ⊆ Finset.Icc 1 m := fun k hk => Finset.mem_Icc.2 ⟨hK k hk, K.le_max' k hk⟩
      simpa using Finset.card_le_card this
    have hn0 : 0 < n := by rw [← hn]; exact Finset.card_pos.2 hne
    have hcard' : (K.erase m).card = n - 1 := by rw [Finset.card_erase_of_mem hmK, hn]
    have h1 := ih (n - 1) (by omega) (K.erase m) (fun k hk => hK k (Finset.mem_of_mem_erase hk)) hcard'
    rw [← Finset.mul_prod_erase K _ hmK, ← hn, show Icc 1 K.card = Icc 1 n by rw [hn],
      show n = (n - 1) + 1 by omega, Finset.prod_Icc_succ_top (by omega)]
    have hnm : (n:ℝ) ≤ m := by exact_mod_cast (by omega : n ≤ m)
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn0
    have hfac : 1 - 1 / (2 * ((n - 1 + 1 : ℕ):ℝ)) ≤ 1 - 1 / (2 * (m:ℝ)) := by
      have : ((n - 1 + 1 : ℕ):ℝ) = n := by congr 1; omega
      rw [this]
      have : 1 / (2 * (m:ℝ)) ≤ 1 / (2 * (n:ℝ)) := one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    have hP : 0 ≤ ∏ i ∈ Icc 1 (n - 1), (1 - 1 / (2 * (i:ℝ))) :=
      Finset.prod_nonneg (fun i hi => half_factor_nonneg i (Finset.mem_Icc.1 hi).1)
    have hmk : 0 ≤ 1 - 1 / (2 * (m:ℝ)) := half_factor_nonneg m (hK m hmK)
    have hP2 : 0 ≤ ∏ k ∈ K.erase m, (1 - 1 / (2 * (k:ℝ))) :=
      Finset.prod_nonneg (fun i hi => half_factor_nonneg i (hK i (Finset.mem_of_mem_erase hi)))
    calc _ ≤ (∏ i ∈ Icc 1 (n - 1), (1 - 1 / (2 * (i:ℝ)))) * (1 - 1 / (2 * (m:ℝ))) :=
          mul_le_mul_of_nonneg_left hfac hP
      _ ≤ (∏ k ∈ K.erase m, (1 - 1 / (2 * (k:ℝ)))) * (1 - 1 / (2 * (m:ℝ))) :=
          mul_le_mul_of_nonneg_right h1 hmk
      _ = _ := mul_comm _ _

/-- Assembly of the product `∏_P ∏_{l ≤ d} (1 - Nm(P)^{-l})` over the primes dividing `q`. -/
theorem prob_assembly (ct n d : ℕ) (hn : 0 < n) (hct : 2 * n ≤ ct) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (g f : ℕ → ℕ) (hf : ∀ p ∈ Q, 1 ≤ f p)
    (hsmall : ∀ p ∈ Q, p ∣ ct → g p ≤ p ^ f p)
    (hbig : ∀ p ∈ Q, ¬ p ∣ ct → ct ∣ p ^ f p - 1 ∧ g p * f p = n) :
    Real.exp (-4 * (Q.filter (· ∣ ct)).card) *
        (if (Q.filter (fun p => ¬ p ∣ ct)).card = 0 then 1
          else 1 / (2 * Real.sqrt (Q.filter (fun p => ¬ p ∣ ct)).card)) ≤
      ∏ p ∈ Q, (∏ l ∈ Icc 1 d, (1 - 1 / (((p ^ f p : ℕ) : ℝ)) ^ l)) ^ g p := by
  have hN2 : ∀ p ∈ Q, 2 ≤ p ^ f p := fun p hp =>
    le_trans (hQ p hp).two_le (Nat.le_self_pow (by have := hf p hp; omega) p)
  have hct0 : (0:ℝ) < ct := by exact_mod_cast (show 0 < ct by omega)
  rw [← Finset.prod_filter_mul_prod_filter_not Q (· ∣ ct)]
  have hnn : ∀ p ∈ Q, 0 ≤ ∏ l ∈ Icc 1 d, (1 - 1 / (((p ^ f p : ℕ) : ℝ)) ^ l) := by
    intro p hp
    apply Finset.prod_nonneg
    intro l hl
    have hN : (2:ℝ) ≤ ((p ^ f p : ℕ) : ℝ) := by exact_mod_cast hN2 p hp
    have : (1:ℝ) ≤ ((p ^ f p : ℕ) : ℝ) ^ l := one_le_pow₀ (by linarith)
    have : 1 / ((p ^ f p : ℕ) : ℝ) ^ l ≤ 1 := by rw [div_le_one (by linarith)]; exact this
    linarith
  apply _root_.mul_le_mul
  · calc Real.exp (-4 * (Q.filter (· ∣ ct)).card) = ∏ p ∈ Q.filter (· ∣ ct), Real.exp (-4) := by
          rw [Finset.prod_const, ← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := by
          apply Finset.prod_le_prod₀ (fun p _ => (Real.exp_pos _).le)
          intro p hp
          have hpQ := Finset.mem_filter.1 hp
          have hl := Q_low_small (p ^ f p) (hN2 p hpQ.1) d
          have hN : (2:ℝ) ≤ ((p ^ f p : ℕ) : ℝ) := by exact_mod_cast hN2 p hpQ.1
          have hg : (g p : ℝ) ≤ ((p ^ f p : ℕ) : ℝ) := by exact_mod_cast hsmall p hpQ.1 hpQ.2
          calc Real.exp (-4) ≤ Real.exp (-4 / ((p ^ f p : ℕ) : ℝ)) ^ g p := by
                rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.2
                rw [show (g p : ℝ) * (-4 / ((p ^ f p : ℕ) : ℝ)) = -4 * ((g p : ℝ) / ((p ^ f p : ℕ) : ℝ)) by ring]
                have : (g p : ℝ) / ((p ^ f p : ℕ) : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hg
                linarith
            _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hl _
  · -- primes not dividing ct
    set B := Q.filter (fun p => ¬ p ∣ ct) with hB
    by_cases h0 : B.card = 0
    · rw [if_pos h0, Finset.card_eq_zero.1 h0]; simp
    rw [if_neg h0]
    let kk : ℕ → ℕ := fun p => (p ^ f p - 1) / ct
    have hkk : ∀ p ∈ B, p ^ f p = ct * kk p + 1 := by
      intro p hp
      obtain ⟨h1, _⟩ := hbig p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2
      have := hN2 p (Finset.mem_filter.1 hp).1
      have h2 : p ^ f p - 1 = ct * kk p := (Nat.mul_div_cancel' h1).symm
      omega
    have hk1 : ∀ p ∈ B, 1 ≤ kk p := by
      intro p hp
      have h := hkk p hp
      have := hN2 p (Finset.mem_filter.1 hp).1
      by_contra h0
      have : kk p = 0 := by omega
      rw [this] at h; omega
    have hinj : Set.InjOn kk B := by
      intro p hp p' hp' h
      have e1 := hkk p hp
      have e2 := hkk p' hp'
      have : p ^ f p = p' ^ f p' := by rw [e1, e2, h]
      have hp1 := hQ p (Finset.mem_filter.1 hp).1
      have hp2 := hQ p' (Finset.mem_filter.1 hp').1
      have hfp : 1 ≤ f p := hf p (Finset.mem_filter.1 hp).1
      have hdvd : p ∣ p' ^ f p' := by rw [← this]; exact dvd_pow_self p (by omega)
      exact (Nat.prime_dvd_prime_iff_eq hp1 hp2).1 (hp1.dvd_of_dvd_pow hdvd)
    have hcardI : (B.image kk).card = B.card := Finset.card_image_of_injOn hinj
    have hw := CycC.wallis_lower B.card
    have hdist := prod_dist_ge (B.image kk) (by
      intro k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hk
      exact hk1 p hp)
    rw [hcardI, Finset.prod_image hinj] at hdist
    calc 1 / (2 * Real.sqrt B.card) ≤ ∏ i ∈ Icc 1 B.card, (1 - 1 / (2 * (i:ℝ))) := hw
      _ ≤ ∏ p ∈ B, (1 - 1 / (2 * (kk p : ℝ))) := hdist
      _ ≤ _ := by
          apply Finset.prod_le_prod₀
          · intro p hp; exact half_factor_nonneg _ (hk1 p hp)
          · intro p hp
            have hpB := Finset.mem_filter.1 hp
            have hN : (2:ℝ) ≤ ((p ^ f p : ℕ) : ℝ) := by exact_mod_cast hN2 p hpB.1
            have hlow := Q_low_big (p ^ f p) (hN2 p hpB.1) d
            have hNm : ((p ^ f p : ℕ) : ℝ) = ct * kk p + 1 := by exact_mod_cast hkk p hp
            have hkR : (1:ℝ) ≤ kk p := by exact_mod_cast hk1 p hp
            have hgn : (g p : ℝ) ≤ n := by
              have := (hbig p hpB.1 hpB.2).2
              have h1 := hf p hpB.1
              exact_mod_cast (by nlinarith : g p ≤ n)
            have hct' : 2 * (n:ℝ) ≤ ct := by exact_mod_cast hct
            set t : ℝ := 1 / (((p ^ f p : ℕ) : ℝ) - 1) with ht
            have ht0 : 0 ≤ t := by rw [ht]; apply div_nonneg zero_le_one; linarith
            have hNm1 : ((p ^ f p : ℕ) : ℝ) - 1 = ct * kk p := by rw [hNm]; ring
            have ht1 : t ≤ 1 := by
              rw [ht, div_le_one (by linarith)]; linarith
            have hbern : 1 - g p * t ≤ (1 - t) ^ g p := by
              have := one_add_mul_le_pow (a := -t) (by linarith) (g p)
              simp only [← sub_eq_add_neg, mul_neg] at this
              linarith
            have hbase : 0 ≤ 1 - t := by linarith
            have hpow : (1 - t) ^ g p ≤ (∏ l ∈ Icc 1 d, (1 - 1 / (((p ^ f p : ℕ) : ℝ)) ^ l)) ^ g p :=
              pow_le_pow_left₀ hbase hlow _
            refine le_trans ?_ hpow
            refine le_trans ?_ hbern
            have : (g p : ℝ) * t ≤ 1 / (2 * (kk p : ℝ)) := by
              rw [ht, hNm1]
              rw [mul_one_div, div_le_div_iff₀ (mul_pos hct0 (by linarith)) (by linarith)]
              nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ kk p) (by linarith : (0:ℝ) ≤ ct - 2 * g p)]
            linarith
  · split_ifs <;> positivity
  · exact Finset.prod_nonneg (fun p hp => pow_nonneg (hnn p (Finset.mem_filter.1 hp).1) _)

end U12L13
