import U13W1_Poly

namespace U13W1

/-- The list of `z ^ i - z ^ (H - i)`. -/
def bpoly (H i : ℕ) : List ℤ := padd (mono i 1) (mono (H - i) (-1))

/-- `∑ c_k * b_(i+k)` as a list. -/
def alphaAux (H : ℕ) : ℕ → List ℤ → List ℤ
  | _, [] => []
  | i, c :: cs => padd (smul c (bpoly H i)) (alphaAux H (i + 1) cs)

/-- The element `a_0 + ∑_{j ≥ 1} a_j (z ^ j + z ^ (-j))` as a list. -/
def alphaList (H : ℕ) : List ℤ → List ℤ
  | [] => []
  | a0 :: cs => padd [a0] (alphaAux H 1 cs)

section
variable {L : Type*} [Field L] [CharZero L] {ζ : L} {H : ℕ}

lemma ev_bpoly (hz : ζ ^ H = -1) {i : ℕ} (hi : i ≤ H) :
    ev ζ (bpoly H i) = ζ ^ i + ζ⁻¹ ^ i := by
  have h0 : ζ ≠ 0 := by
    rintro rfl
    rcases Nat.eq_zero_or_pos H with rfl | hH
    · have : (2 : L) = 0 := by simp at hz; linear_combination hz
      exact absurd this two_ne_zero
    · simp [zero_pow hH.ne'] at hz
  have h1 : ζ ^ (H - i) * ζ ^ i = -1 := by rw [← pow_add, Nat.sub_add_cancel hi, hz]
  rw [bpoly, ev_padd, ev_mono', ev_mono']
  have h2 : ζ ^ (H - i) = -(ζ ^ i)⁻¹ := by
    field_simp; linear_combination h1
  rw [h2, inv_pow]; push_cast; ring


lemma ev_integral (hζ : IsIntegral ℤ ζ) : ∀ p : List ℤ, IsIntegral ℤ (ev ζ p)
  | [] => by simpa [ev] using isIntegral_zero
  | a :: p => by
    simp only [ev]
    exact (isIntegral_algebraMap (x := a)).add (hζ.mul (ev_integral hζ p)) |> fun h => by
      simpa using h

variable (K' : IntermediateField ℚ L)

lemma cheb_mem (hθ : ζ + ζ⁻¹ ∈ K') (i : ℕ) : ζ ^ i + ζ⁻¹ ^ i ∈ K' := by
  have key : ∀ i : ℕ, (ζ ^ i + ζ⁻¹ ^ i ∈ K') ∧ (ζ ^ (i + 1) + ζ⁻¹ ^ (i + 1) ∈ K') := by
    intro i
    induction i with
    | zero =>
      refine ⟨?_, by simpa using hθ⟩
      have : ((2 : ℚ) : L) ∈ K' := K'.algebraMap_mem 2
      simpa [one_add_one_eq_two] using this
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      rcases eq_or_ne ζ 0 with h0 | h0
      · subst h0
        simpa using K'.zero_mem
      have hw : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ h0
      have : ζ ^ (i + 1 + 1) + ζ⁻¹ ^ (i + 1 + 1) =
          (ζ + ζ⁻¹) * (ζ ^ (i + 1) + ζ⁻¹ ^ (i + 1)) - (ζ ^ i + ζ⁻¹ ^ i) := by
        linear_combination (-(ζ⁻¹ ^ i) - ζ ^ i) * hw
      rw [this]
      exact K'.sub_mem (K'.mul_mem hθ ih.2) ih.1
  exact (key i).1

lemma ev_alphaAux_mem (hB : ∀ i, ζ ^ i + ζ⁻¹ ^ i ∈ K') (hz : ζ ^ H = -1) :
    ∀ (cs : List ℤ) (i : ℕ), i + cs.length ≤ H + 1 → ev ζ (alphaAux H i cs) ∈ K'
  | [], i, _ => by simp [alphaAux, ev]
  | c :: cs, i, h => by
    have hi : i ≤ H := by simp at h; omega
    have ih := ev_alphaAux_mem hB hz cs (i + 1) (by simp at h; omega)
    rw [alphaAux, ev_padd, ev_smul, ev_bpoly hz hi]
    refine K'.add_mem (K'.mul_mem ?_ (hB i)) ?_
    · exact K'.intCast_mem c
    · simpa [ev] using ih

lemma ev_alphaList_mem (hB : ∀ i, ζ ^ i + ζ⁻¹ ^ i ∈ K') (hz : ζ ^ H = -1) (a : List ℤ)
    (ha : a.length ≤ H + 1) : ev ζ (alphaList H a) ∈ K' := by
  cases a with
  | nil => simp [alphaList, ev]
  | cons a0 cs =>
    have := ev_alphaAux_mem K' hB hz cs 1 (by simp at ha; omega)
    rw [alphaList, ev_padd]
    refine K'.add_mem ?_ this
    simp [ev]

end


/-- The list-level doubling chain. -/
def liter (H g : ℕ) : ℕ → List ℤ → List ℤ
  | 0, p => p
  | s + 1, p => liter H g s (step H (g ^ (2 ^ s) % (2 * H)) p)

end U13W1
