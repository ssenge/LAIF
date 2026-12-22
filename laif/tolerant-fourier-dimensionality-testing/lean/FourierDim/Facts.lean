import FourierDim.Model

/-!
# Parseval and the facts (Y) and (N) of [1]
-/

namespace FourierDim

variable {n : ℕ}

lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h2 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;> simp [sgn, h2]

lemma chi_add_right (s y z : V n) : chi s (y + z) = chi s y * chi s z := by
  simp only [chi, Pi.add_apply, mul_add, Finset.sum_add_distrib, sgn_add]

lemma chi_comm (s y : V n) : chi s y = chi y s := by simp only [chi, mul_comm]

lemma chi_add_left (s t y : V n) : chi (s + t) y = chi s y * chi t y := by
  rw [chi_comm, chi_add_right, chi_comm y s, chi_comm y t]

@[simp] lemma chi_zero_right (s : V n) : chi s 0 = 1 := by simp [chi, sgn]

lemma sum_chi (y : V n) : ∑ s, chi s y = if y = 0 then (2 : ℝ) ^ n else 0 := by
  split_ifs with h
  · subst h
    rw [Finset.sum_congr rfl fun s _ => chi_zero_right s]
    simp [Fintype.card_fun, ZMod.card]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    have h01 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    have hc : chi (Pi.single i 1) y = -1 := by
      have : ∑ j, (Pi.single i 1 : V n) j * y j = 1 := by
        rw [Finset.sum_eq_single i]
        · rw [Pi.single_eq_same, one_mul]; exact h01 _ hi
        · intro j _ hj; rw [Pi.single_eq_of_ne hj, zero_mul]
        · simp
      simp [chi, this, sgn]
    have : ∑ s, chi s y = ∑ s, chi (Pi.single i 1 + s) y :=
      (Fintype.sum_equiv (Equiv.addLeft (Pi.single i 1 : V n))
        (fun s : V n => chi (Pi.single i 1 + s) y) (fun s : V n => chi s y) (fun _ => by simp only [Equiv.coe_addLeft, Equiv.coe_addRight])).symm
    simp only [chi_add_left, hc, neg_one_mul, Finset.sum_neg_distrib] at this
    linarith

lemma add_self_V (y : V n) : y + y = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (y i)

lemma add_eq_zero_iff_V (y z : V n) : y + z = 0 ↔ y = z := by
  constructor
  · intro h
    calc y = y + (z + z) := by rw [add_self_V, add_zero]
      _ = z := by rw [← add_assoc, h, zero_add]
  · rintro rfl; exact add_self_V _

/-- Fourier inversion. -/
lemma fourier_inv (f : V n → ℝ) (y : V n) : ∑ s, fhat f s * chi s y = f y := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have : ∑ s, fhat f s * chi s y = (∑ z, f z * ∑ s, chi s (z + y)) / 2 ^ n := by
    simp only [fhat, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul, Finset.mul_sum,
      chi_add_right, mul_assoc]
    rw [Finset.sum_comm]
  rw [this]
  simp [sum_chi, add_eq_zero_iff_V, h2]

/-- Parseval. -/
lemma parseval (f : V n → ℝ) : ∑ s, fhat f s ^ 2 = (∑ y, f y ^ 2) / 2 ^ n := by
  have : ∑ s, fhat f s ^ 2 = (∑ y, f y * ∑ s, fhat f s * chi s y) / 2 ^ n := by
    have : ∀ s, fhat f s ^ 2 = (∑ y, f y * (fhat f s * chi s y)) / 2 ^ n := by
      intro s
      rw [sq]
      nth_rw 2 [fhat]
      rw [← mul_div_assoc, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun y _ => by ring
    simp only [this, ← Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [this]
  simp only [fourier_inv, sq]

lemma fhat_sub (f g : V n → ℝ) (s : V n) : fhat (fun y => f y - g y) s = fhat f s - fhat g s := by
  simp only [fhat, sub_mul, Finset.sum_sub_distrib, sub_div]

lemma IsSign.sq {f : V n → ℝ} (hf : IsSign f) (y : V n) : f y ^ 2 = 1 := by
  rcases hf y with h | h <;> simp [h]

lemma sum_fhat_sq {f : V n → ℝ} (hf : IsSign f) : ∑ s, fhat f s ^ 2 = 1 := by
  rw [parseval]
  simp [hf.sq, V, ZMod.card]

lemma mass_nonneg (f : V n → ℝ) (W : Submodule (ZMod 2) (V n)) : 0 ≤ mass f W := by
  unfold mass
  exact Finset.sum_nonneg fun s _ => by split_ifs <;> positivity

lemma mass_le_one {f : V n → ℝ} (hf : IsSign f) (W : Submodule (ZMod 2) (V n)) : mass f W ≤ 1 := by
  rw [← sum_fhat_sq hf]
  unfold mass
  exact Finset.sum_le_sum fun s _ => by
    split_ifs
    · positivity
    · exact le_rfl

/-- Fact (Y) [1, Lemma 5.1]. -/
theorem fact_Y {f g : V n → ℝ} (hf : IsSign f) (hg : IsSign g) {α ε : ℝ} (hd : dist f g ≤ α * ε) :
    mass f (fspan g) ≤ 4 * α * ε := by
  have h1 : mass f (fspan g) ≤ ∑ s, fhat (fun y => f y - g y) s ^ 2 := by
    unfold mass
    refine Finset.sum_le_sum fun s _ => ?_
    split_ifs with h
    · positivity
    · have : fhat g s = 0 := by
        by_contra h0
        exact h (Submodule.subset_span h0)
      rw [fhat_sub, this, sub_zero]
  have h2 : ∑ y, (f y - g y) ^ 2 = 4 * ((Finset.univ.filter fun y => f y ≠ g y).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rcases hf y with h | h <;> rcases hg y with h' | h' <;> rw [h, h'] <;> norm_num
  rw [parseval, h2] at h1
  unfold dist at hd
  rw [mul_div_assoc] at h1
  linarith

lemma exists_annihilator (U : Submodule (ZMod 2) (V n)) (t : V n) (ht : t ∉ U) :
    ∃ z : V n, (∀ s ∈ U, chi s z = 1) ∧ chi t z = -1 := by
  obtain ⟨φ, hφt, hφU⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ht inferInstance
  set z : V n := fun i => φ (Pi.single i 1) with hz
  have hφ : ∀ s : V n, φ s = ∑ i, s i * z i := by
    intro s
    conv_lhs => rw [pi_eq_sum_univ' s]
    simp only [map_sum, map_smul, smul_eq_mul, hz]
  refine ⟨z, fun s hs => ?_, ?_⟩
  · have : φ s = 0 := by
      have : φ s ∈ U.map φ := Submodule.mem_map_of_mem hs
      rwa [hφU, Submodule.mem_bot] at this
    simp [chi, ← hφ, this, sgn]
  · simp [chi, ← hφ, sgn, hφt]

open Classical in
/-- Fact (N) [1, Corollary 3.1]. -/
theorem fact_N {f : V n → ℝ} (hf : IsSign f) {k : ℕ} {ε : ℝ} (hno : NoInst f k ε)
    (U : Submodule (ZMod 2) (V n)) (hU : Module.finrank (ZMod 2) U ≤ k) : 2 * ε ≤ mass f U := by
  set h : V n → ℝ := fun y => ∑ s, (if s ∈ U then fhat f s else 0) * chi s y with hh
  set g : V n → ℝ := fun y => if 0 ≤ h y then 1 else -1 with hgdef
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hg : IsSign g := fun y => by
    by_cases c : 0 ≤ h y <;> simp [hgdef, c]
  have horth : ∀ s t : V n, ∑ y, chi s y * chi t y = if s = t then (2 : ℝ) ^ n else 0 := by
    intro s t
    simp_rw [← chi_add_left, chi_comm (s + t)]
    rw [sum_chi]
    simp only [add_eq_zero_iff_V]
  have hhat : ∀ t, fhat h t = if t ∈ U then fhat f t else 0 := by
    intro t
    have : ∑ y, h y * chi t y = (if t ∈ U then fhat f t else 0) * 2 ^ n := by
      simp only [hh, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, horth, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true]
    rw [fhat, this, mul_div_assoc, div_self h2n, mul_one]
  -- `h` is an average of `f` over the annihilator of `U`
  set Z : Finset (V n) := Finset.univ.filter fun z => ∀ s ∈ U, chi s z = 1 with hZ
  have hZ0 : (0 : V n) ∈ Z := by simp [hZ]
  have hZcard : (0 : ℝ) < Z.card := by exact_mod_cast Finset.card_pos.mpr ⟨0, hZ0⟩
  have hZadd : ∀ a ∈ Z, ∀ b ∈ Z, a + b ∈ Z := by
    intro a ha b hb
    simp only [hZ, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
    intro s hs
    rw [chi_add_right, ha s hs, hb s hs, mul_one]
  have hZsum : ∀ t : V n, ∑ z ∈ Z, chi t z = if t ∈ U then (Z.card : ℝ) else 0 := by
    intro t
    split_ifs with ht
    · rw [Finset.cast_card]
      exact Finset.sum_congr rfl fun z hz => (Finset.mem_filter.mp hz).2 t ht
    · obtain ⟨z0, hz0U, hz0t⟩ := exists_annihilator U t ht
      have hz0 : z0 ∈ Z := by simpa [hZ] using hz0U
      have : ∑ z ∈ Z, chi t z = ∑ z ∈ Z, chi t (z0 + z) := by
        refine Finset.sum_bij' (fun z _ => z0 + z) (fun z _ => z0 + z) (fun z hz => hZadd _ hz0 _ hz)
          (fun z hz => hZadd _ hz0 _ hz) (fun z _ => ?_) (fun z _ => ?_) (fun z _ => ?_)
        all_goals simp [← add_assoc, add_self_V]
      simp only [chi_add_right, hz0t, neg_one_mul, Finset.sum_neg_distrib] at this
      linarith
  have hbound : ∀ y, |h y| ≤ 1 := by
    intro y
    have : ∑ z ∈ Z, f (y + z) = Z.card * h y := by
      have e : ∀ z, f (y + z) = ∑ s, fhat f s * chi s y * chi s z := by
        intro z
        rw [← fourier_inv f (y + z)]
        exact Finset.sum_congr rfl fun s _ => by rw [chi_add_right, mul_assoc]
      simp only [e, hh, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.mul_sum, hZsum]
      split_ifs <;> ring
    have habs : |∑ z ∈ Z, f (y + z)| ≤ Z.card := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      rw [Finset.cast_card]
      refine Finset.sum_congr rfl fun z _ => ?_
      rcases hf (y + z) with e | e <;> simp [e]
    rw [this, abs_mul, Nat.abs_cast] at habs
    exact le_of_mul_le_mul_left (by rwa [mul_one]) hZcard
  have hinv : ∀ z ∈ Z, ∀ y, g (y + z) = g y := by
    intro z hz y
    have : h (y + z) = h y := by
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs with hs
      · rw [chi_add_right, (Finset.mem_filter.mp hz).2 s hs, mul_one]
      · simp
    simp only [hgdef, this]
  have hsupp : ∀ t, fhat g t ≠ 0 → t ∈ U := by
    intro t ht
    by_contra htU
    obtain ⟨z, hzU, hzt⟩ := exists_annihilator U t htU
    have hz : z ∈ Z := by simpa [hZ] using hzU
    have hsum : ∑ y, g y * chi t y = ∑ y, g (y + z) * chi t (y + z) :=
      (Fintype.sum_equiv (Equiv.addRight z) (fun y : V n => g (y + z) * chi t (y + z))
        (fun y : V n => g y * chi t y) (fun _ => by simp only [Equiv.coe_addLeft, Equiv.coe_addRight])).symm
    simp only [hinv z hz, chi_add_right, hzt, mul_neg, mul_one, Finset.sum_neg_distrib] at hsum
    have : ∑ y, g y * chi t y = 0 := by linarith
    exact ht (by rw [fhat, this, zero_div])
  have hdim : FDimLE g k :=
    le_trans (Submodule.finrank_mono (Submodule.span_le.mpr hsupp)) hU
  have hd := hno g hg hdim
  have hmass : ∑ s, (if s ∈ U then fhat f s ^ 2 else 0) = 1 - mass f U := by
    rw [← sum_fhat_sq hf, mass, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
  have hh2 : ∑ y, h y ^ 2 = 2 ^ n * (1 - mass f U) := by
    have : (∑ y, h y ^ 2) / 2 ^ n = 1 - mass f U := by
      rw [← parseval, ← hmass]
      exact Finset.sum_congr rfl fun s _ => by rw [hhat]; split_ifs <;> ring
    rw [← this]; field_simp
  -- `E[f g] = E[h g]`
  have hcoef : ∀ (F : V n → ℝ) (s : V n), ∑ y, F y * chi s y = 2 ^ n * fhat F s := by
    intro F s; rw [fhat]; field_simp
  have hpair : ∀ (a : V n → ℝ) (F : V n → ℝ),
      ∑ y, F y * ∑ s, a s * chi s y = ∑ s, a s * (2 ^ n * fhat F s) := by
    intro a F
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← hcoef, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hfg : ∑ y, f y * g y = ∑ y, g y * h y := by
    have e1 : ∑ y, f y * g y = ∑ y, f y * ∑ s, fhat g s * chi s y := by simp only [fourier_inv]
    rw [e1, hpair]
    simp only [hh]
    rw [hpair]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs with hs
    · ring
    · have : fhat g s = 0 := by
        by_contra c; exact hs (hsupp s c)
      simp [this]
  have hpt : ∀ y, 4 * (if f y ≠ g y then (1 : ℝ) else 0) = 2 - 2 * (f y * g y) := by
    intro y
    rcases hf y with a | a <;> rcases hg y with b | b <;> rw [a, b] <;> norm_num
  have hpt2 : ∀ y, h y ^ 2 ≤ g y * h y := by
    intro y
    have hb := abs_le.mp (hbound y)
    by_cases c : 0 ≤ h y
    · have e : g y = 1 := by simp [hgdef, c]
      rw [e]; nlinarith
    · have e : g y = -1 := by simp [hgdef, c]
      rw [e]; nlinarith
  have hsum := Finset.sum_congr rfl fun y (_ : y ∈ Finset.univ) => hpt y
  have hsum2 := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hpt2 y
  rw [← Finset.mul_sum, Finset.sum_boole, Finset.sum_sub_distrib, ← Finset.mul_sum, hfg] at hsum
  have hc : (∑ _y : V n, (2 : ℝ)) = 2 ^ n * 2 := by
    simp [Fintype.card_fun, ZMod.card]
  rw [hc] at hsum
  rw [hh2] at hsum2
  have h4 : 4 * ((Finset.univ.filter fun y => f y ≠ g y).card : ℝ) ≤ 2 ^ n * (2 * mass f U) := by
    nlinarith
  have h5 : dist f g ≤ mass f U / 2 := by
    unfold dist
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

end FourierDim
