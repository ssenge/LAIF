import Mathlib

/-!
# Real estimates for the Euler-type products in Lemma 13
-/

open Finset

namespace U12L13

/-- A sum of reciprocals of distinct positive integers is at most the harmonic number of their
number. -/
theorem sum_inv_le_harmonic (S : Finset ℕ) (hS : ∀ k ∈ S, 1 ≤ k) :
    ∑ k ∈ S, (1 : ℝ) / k ≤ (harmonic S.card : ℝ) := by
  induction' hn : S.card using Nat.strong_induction_on with n ih generalizing S
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp at hn; subst hn; simp
  · set m := S.max' hne with hm
    have hmS : m ∈ S := S.max'_mem hne
    have hcard : S.card ≤ m := by
      have : S ⊆ Finset.Icc 1 m := fun k hk => Finset.mem_Icc.2 ⟨hS k hk, S.le_max' k hk⟩
      simpa using Finset.card_le_card this
    have hcard' : (S.erase m).card = n - 1 := by rw [Finset.card_erase_of_mem hmS, hn]
    have hn0 : 0 < n := by rw [← hn]; exact Finset.card_pos.2 hne
    have h1 := ih (n - 1) (by omega) (S.erase m) (fun k hk => hS k (Finset.mem_of_mem_erase hk)) hcard'
    rw [← Finset.add_sum_erase S _ hmS]
    have hm1 : (1:ℝ) / m ≤ 1 / (n:ℝ) := by
      apply one_div_le_one_div_of_le (by exact_mod_cast hn0)
      rw [← hn]; exact_mod_cast hcard
    have hh : (harmonic n : ℝ) = (harmonic (n - 1) : ℝ) + 1 / (n:ℝ) := by
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      simp [harmonic_succ]
    rw [hh]
    linarith

theorem sum_inv_le_one_add_log (S : Finset ℕ) (hS : ∀ k ∈ S, 1 ≤ k) :
    ∑ k ∈ S, (1 : ℝ) / k ≤ 1 + Real.log S.card := by
  refine (sum_inv_le_harmonic S hS).trans ?_
  exact_mod_cast harmonic_le_one_add_log S.card

/-- `(1 - y)⁻¹ ≤ exp (2 y)` for `0 ≤ y ≤ 1/2`. -/
theorem inv_one_sub_le_exp (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) :
    (1 - y)⁻¹ ≤ Real.exp (2 * y) := by
  have hy : 0 < 1 - y := by linarith
  rw [inv_le_comm₀ hy (Real.exp_pos _), ← Real.exp_neg]
  have := Real.one_sub_le_exp_neg (2 * y) |> fun _ => (by
    -- 1 - y ≥ exp (-2y) on [0, 1/2]
    have h := Real.add_one_le_exp (2 * y)
    have h2 : Real.exp (-(2 * y)) * Real.exp (2 * y) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-(2 * y)), Real.exp_pos (2 * y), Real.add_one_le_exp (-(2 * y)),
      Real.exp_neg (2 * y)] : Real.exp (-(2 * y)) ≤ 1 - y)
  exact this

theorem pow_inv_le_exp (N g : ℕ) (hN : 2 ≤ N) :
    (1 - 1 / (N:ℝ)) ^ (-(g:ℤ)) ≤ Real.exp (2 * g / N) := by
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hy0 : 0 ≤ 1 / (N:ℝ) := by positivity
  have hy1 : 1 / (N:ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hN'
  have h := inv_one_sub_le_exp _ hy0 hy1
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  calc ((1 - 1 / (N:ℝ))⁻¹) ^ g ≤ (Real.exp (2 * (1 / N))) ^ g :=
        pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) h g
    _ = Real.exp (2 * g / N) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

/-- Assembly of the Euler product over the primes dividing `q`. -/
theorem euler_assembly (ct n : ℕ) (hn : 0 < n) (hct : 2 * n ≤ ct) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (g f : ℕ → ℕ) (hf : ∀ p ∈ Q, 1 ≤ f p)
    (hsmall : ∀ p ∈ Q, p ∣ ct → g p ≤ p ^ f p)
    (hbig : ∀ p ∈ Q, ¬ p ∣ ct → ct ∣ p ^ f p - 1 ∧ g p * f p = n) :
    ∏ p ∈ Q, (1 - 1 / ((p ^ f p : ℕ) : ℝ)) ^ (-(g p : ℤ)) ≤
      Real.exp (2 * (Q.filter (· ∣ ct)).card) *
        max 1 (Real.exp 1 * (Q.filter (fun p => ¬ p ∣ ct)).card) := by
  have hN2 : ∀ p ∈ Q, 2 ≤ p ^ f p := fun p hp =>
    le_trans (hQ p hp).two_le (Nat.le_self_pow (by have := hf p hp; omega) p)
  rw [← Finset.prod_filter_mul_prod_filter_not Q (· ∣ ct)]
  have hpos : ∀ p ∈ Q, 0 ≤ (1 - 1 / ((p ^ f p : ℕ) : ℝ)) ^ (-(g p : ℤ)) := by
    intro p hp
    have : (2:ℝ) ≤ ((p ^ f p : ℕ) : ℝ) := by exact_mod_cast hN2 p hp
    apply zpow_nonneg
    have : 1 / ((p ^ f p : ℕ) : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
    linarith
  apply _root_.mul_le_mul
  · -- primes dividing ct
    calc ∏ p ∈ Q.filter (· ∣ ct), (1 - 1 / ((p ^ f p : ℕ) : ℝ)) ^ (-(g p : ℤ))
        ≤ ∏ p ∈ Q.filter (· ∣ ct), Real.exp 2 := by
          apply Finset.prod_le_prod₀
          · intro p hp; exact hpos p (Finset.mem_filter.1 hp).1
          · intro p hp
            have hpQ := (Finset.mem_filter.1 hp)
            refine (pow_inv_le_exp _ _ (hN2 p hpQ.1)).trans (Real.exp_le_exp.2 ?_)
            have hg : (g p : ℝ) ≤ ((p ^ f p : ℕ) : ℝ) := by exact_mod_cast hsmall p hpQ.1 hpQ.2
            have hN : (0:ℝ) < ((p ^ f p : ℕ) : ℝ) := by
              have : (2:ℝ) ≤ ((p ^ f p : ℕ) : ℝ) := by exact_mod_cast hN2 p hpQ.1
              linarith
            rw [div_le_iff₀ hN]; nlinarith
      _ = Real.exp (2 * (Q.filter (· ∣ ct)).card) := by
          rw [Finset.prod_const, ← Real.exp_nat_mul]; congr 1; ring
  · -- primes not dividing ct
    set B := Q.filter (fun p => ¬ p ∣ ct) with hB
    rcases B.eq_empty_or_nonempty with he | hne
    · rw [he]; simp
    · have hBpos : 0 < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hne
      have hct0 : (0:ℝ) < ct := by exact_mod_cast (show 0 < ct by omega)
      -- the integers k p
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
      have hsumk : ∑ k ∈ B.image kk, (1:ℝ) / k ≤ 1 + Real.log B.card := by
        have := sum_inv_le_one_add_log (B.image kk) (by
          intro k hk
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hk
          exact hk1 p hp)
        rwa [hcardI] at this
      rw [Finset.sum_image hinj] at hsumk
      -- bound the product
      calc ∏ p ∈ B, (1 - 1 / ((p ^ f p : ℕ) : ℝ)) ^ (-(g p : ℤ))
          ≤ ∏ p ∈ B, Real.exp (2 * (n:ℝ) / (ct * kk p)) := by
            apply Finset.prod_le_prod₀
            · intro p hp; exact hpos p (Finset.mem_filter.1 hp).1
            · intro p hp
              have hpB := Finset.mem_filter.1 hp
              refine (pow_inv_le_exp _ _ (hN2 p hpB.1)).trans (Real.exp_le_exp.2 ?_)
              have hgn : (g p : ℝ) ≤ n := by
                have := (hbig p hpB.1 hpB.2).2
                have h1 := hf p hpB.1
                exact_mod_cast (by nlinarith : g p ≤ n)
              have hk := hk1 p hp
              have hkR : (1:ℝ) ≤ kk p := by exact_mod_cast hk
              have hN : ((p ^ f p : ℕ) : ℝ) = ct * kk p + 1 := by exact_mod_cast hkk p hp
              rw [hN]
              have hckpos : (0:ℝ) < ct * kk p := by positivity
              rw [div_le_div_iff₀ (by linarith) hckpos]
              nlinarith
        _ = Real.exp (∑ p ∈ B, 2 * (n:ℝ) / (ct * kk p)) := by rw [Real.exp_sum]
        _ ≤ Real.exp (1 + Real.log B.card) := by
            apply Real.exp_le_exp.2
            have : ∑ p ∈ B, 2 * (n:ℝ) / (ct * kk p) = (2 * n / ct) * ∑ p ∈ B, (1:ℝ) / kk p := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; field_simp
            rw [this]
            have hr : 2 * (n:ℝ) / ct ≤ 1 := by
              rw [div_le_one hct0]; exact_mod_cast hct
            have hs0 : 0 ≤ ∑ p ∈ B, (1:ℝ) / kk p := Finset.sum_nonneg (fun _ _ => by positivity)
            have hl : 0 ≤ 1 + Real.log B.card := by
              have : 0 ≤ Real.log B.card := Real.log_nonneg (by exact_mod_cast Finset.card_pos.2 hne)
              linarith
            calc 2 * (n:ℝ) / ct * ∑ p ∈ B, (1:ℝ) / kk p ≤ 1 * ∑ p ∈ B, (1:ℝ) / kk p :=
                  _root_.mul_le_mul_of_nonneg_right hr hs0
              _ ≤ 1 + Real.log B.card := by linarith
        _ = Real.exp 1 * B.card := by rw [Real.exp_add, Real.exp_log hBpos]
        _ ≤ max 1 (Real.exp 1 * B.card) := le_max_right _ _
  · exact Finset.prod_nonneg (fun p hp => hpos p (Finset.mem_filter.1 hp).1 |> fun h => by
      exact zpow_nonneg (by
        have hh : (2:ℝ) ≤ ((p ^ f p : ℕ) : ℝ) := by exact_mod_cast hN2 p (Finset.mem_filter.1 hp).1
        have : 1 / ((p ^ f p : ℕ) : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hh
        linarith) _)
  · positivity

end U12L13
