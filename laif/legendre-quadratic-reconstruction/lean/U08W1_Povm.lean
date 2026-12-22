import U08W1_Linear
import LegG

/-!
# Decoder of a circuit family

A circuit acting on `n` qubits, with the `N` coset qubits placed on the qubits `inp` and all other qubits
in the state `|0⟩`, followed by the measurement of the register `out` of `Nat.clog 2 p` qubits, defines
the measurement operators `M t' = ∑_{c : decode (c ∘ out) = t'} |U e_b ⟩⟨ ... |` of a positive operator
valued measure on the coset qubits. The operators are positive semidefinite and sum to the identity, because
the map `b ↦ U (embed (basis b))` is an isometry.
-/

namespace U08W1
open scoped Classical Matrix ComplexOrder

variable {n m l : ℕ}

/-- Placement of a vector on `N` qubits onto the qubits `inp` of `n` qubits, all other qubits in `|0⟩`. -/
def embed {N : ℕ} (inp : Fin N → Fin n) (v : (Fin N → Bool) → ℂ) : Bits n → ℂ :=
  fun c => if (∀ q, (∀ i, inp i ≠ q) → c q = false) then v (fun i => c (inp i)) else 0

/-- Probability that measuring the register `out` after running `C` from the state `ψ` gives `w`. -/
noncomputable def outProbFrom {k : ℕ} (O : Bits m → Bits l) (C : Circ n m l) (out : Fin k → Fin n)
    (w : Bits k) (ψ : Bits n → ℂ) : ℝ :=
  ∑ b : Bits n, if ∀ j, b (out j) = w j then ‖run O C ψ b‖ ^ 2 else 0

lemma outProb_eq_outProbFrom {k : ℕ} (O : Bits m → Bits l) (C : Circ n m l) (out : Fin k → Fin n)
    (w : Bits k) : outProb O C out w = outProbFrom O C out w (basis (fun _ => false)) := rfl

/-- The output pattern `w` encodes the residue `t`. -/
def Encodes {p : ℕ} [NeZero p] {k : ℕ} (w : Bits k) (t : ZMod p) : Prop := natOfBits w = t.val

/-- Success probability of a circuit family, averaged over the labels, for the hidden shift `t`. -/
noncomputable def circSuccess (p N n : ℕ) [NeZero p] (circ : (Fin N → ZMod p) → Circ n 0 0)
    (inp : Fin N → Fin n) (out : Fin (Nat.clog 2 p) → Fin n) (t : ZMod p) : ℝ :=
  (1 / (p : ℝ) ^ N) * ∑ k : Fin N → ZMod p, ∑ w : Bits (Nat.clog 2 p),
    (if Encodes w t then outProbFrom noOracle (circ k) out w (embed inp (LegG.tensorVec t k)) else 0)

/-! ### Embedding -/

lemma embed_eq_sum {N : ℕ} (inp : Fin N → Fin n) (v : (Fin N → Bool) → ℂ) :
    embed inp v = ∑ b, v b • embed inp (basis b) := by
  funext c
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, embed, basis]
  by_cases h : ∀ q, (∀ i, inp i ≠ q) → c q = false
  · simp [h]
  · simp [h]

/-- The padding of `b` by zeros. -/
noncomputable def ext {N : ℕ} (inp : Fin N → Fin n) (b : Fin N → Bool) : Bits n :=
  fun q => if h : ∃ i, inp i = q then b h.choose else false

lemma ext_inp {N : ℕ} {inp : Fin N → Fin n} (hinj : Function.Injective inp) (b : Fin N → Bool) (i : Fin N) :
    ext inp b (inp i) = b i := by
  have h : ∃ j, inp j = inp i := ⟨i, rfl⟩
  simp only [ext, dif_pos h]
  rw [hinj h.choose_spec]

lemma ext_supp {N : ℕ} (inp : Fin N → Fin n) (b : Fin N → Bool) :
    ∀ q, (∀ i, inp i ≠ q) → ext inp b q = false := by
  intro q hq
  have : ¬ ∃ i, inp i = q := fun ⟨i, hi⟩ => hq i hi
  simp [ext, this]

lemma embed_basis {N : ℕ} {inp : Fin N → Fin n} (hinj : Function.Injective inp) (b : Fin N → Bool) :
    embed inp (basis b) = basis (ext inp b) := by
  funext c
  simp only [embed, basis]
  by_cases hs : ∀ q, (∀ i, inp i ≠ q) → c q = false
  · rw [if_pos hs]
    by_cases hc : c = ext inp b
    · subst hc; simp [ext_inp hinj]
    · have : (fun i => c (inp i)) ≠ b := by
        intro h
        apply hc
        funext q
        by_cases hq : ∃ i, inp i = q
        · obtain ⟨i, rfl⟩ := hq
          rw [ext_inp hinj, ← h]
        · have hq' : ∀ i, inp i ≠ q := fun i hi => hq ⟨i, hi⟩
          rw [hs q hq', ext_supp inp b q hq']
      simp [this, hc]
  · rw [if_neg hs]
    have : c ≠ ext inp b := by
      intro h; apply hs; subst h; exact ext_supp inp b
    simp [this]

lemma ip_basis {N : ℕ} (b b' : Bits N) :
    ip (basis b) (basis b') = if b = b' then 1 else 0 := by
  unfold ip basis
  by_cases h : b = b'
  · subst h; simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero (fun c _ => ?_)
    by_cases hc : c = b
    · subst hc; simp [h]
    · simp [hc]

/-! ### The measurement operators -/

/-- Residue read off an output pattern; patterns that encode no residue are read as `0`. -/
noncomputable def decodeW (p : ℕ) [NeZero p] {k : ℕ} (w : Bits k) : ZMod p :=
  if natOfBits w < p then ((natOfBits w : ℕ) : ZMod p) else 0

lemma decodeW_eq_iff {p : ℕ} [NeZero p] {k : ℕ} (w : Bits k) (t : ZMod p) :
    decodeW p w = t ↔ Encodes w t ∨ (t = 0 ∧ p ≤ natOfBits w) := by
  unfold decodeW Encodes
  by_cases h : natOfBits w < p
  · rw [if_pos h]
    constructor
    · intro e; left; rw [← e, ZMod.val_cast_of_lt h]
    · rintro (e | ⟨-, e⟩)
      · rw [e, ZMod.natCast_zmod_val]
      · omega
  · rw [if_neg h]
    constructor
    · intro e; right; exact ⟨e.symm, by omega⟩
    · rintro (e | ⟨e, -⟩)
      · exfalso; have := ZMod.val_lt t; omega
      · exact e.symm

lemma encodes_imp_decodeW {p : ℕ} [NeZero p] {k : ℕ} {w : Bits k} {t : ZMod p} (h : Encodes w t) :
    decodeW p w = t := (decodeW_eq_iff w t).2 (Or.inl h)

/-- Amplitude of the basis state `c` after running `C` on the data basis state `b`. -/
noncomputable def amp {N : ℕ} (C : Circ n 0 0) (inp : Fin N → Fin n) (b : Fin N → Bool) (c : Bits n) : ℂ :=
  run noOracle C (embed inp (basis b)) c

/-- The measurement operators of the circuit `C` for the guess `t'`. -/
noncomputable def circM (p : ℕ) [NeZero p] {N : ℕ} (C : Circ n 0 0) (inp : Fin N → Fin n)
    {k : ℕ} (out : Fin k → Fin n) (t' : ZMod p) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  fun b b' => ∑ c : Bits n, if decodeW p (fun j => c (out j)) = t' then star (amp C inp b c) * amp C inp b' c else 0

lemma circM_psd (p : ℕ) [NeZero p] {N : ℕ} (C : Circ n 0 0) (inp : Fin N → Fin n)
    {k : ℕ} (out : Fin k → Fin n) (t' : ZMod p) : (circM p C inp out t').PosSemidef := by
  have : circM p C inp out t' = ∑ c : Bits n, if decodeW p (fun j => c (out j)) = t' then
      Matrix.vecMulVec (fun b => star (amp C inp b c)) (star fun b => star (amp C inp b c)) else 0 := by
    ext b b'
    simp only [circM, Matrix.sum_apply]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    split_ifs <;> simp [Matrix.vecMulVec_apply]
  rw [this]
  refine Matrix.posSemidef_sum _ (fun c _ => ?_)
  split_ifs
  · exact Matrix.posSemidef_vecMulVec_self_star _
  · exact Matrix.PosSemidef.zero

lemma amp_gram (p : ℕ) {N : ℕ} (C : Circ n 0 0) (hwf : ∀ i ∈ C, i.WF) {inp : Fin N → Fin n}
    (hinj : Function.Injective inp) (b b' : Fin N → Bool) :
    ∑ c : Bits n, star (amp C inp b c) * amp C inp b' c = if b = b' then 1 else 0 := by
  have := inner_run noOracle C hwf (embed inp (basis b)) (embed inp (basis b'))
  unfold ip at this
  unfold amp
  rw [this, embed_basis hinj, embed_basis hinj]
  have h := ip_basis (ext inp b) (ext inp b')
  unfold ip at h
  rw [h]
  have : ext inp b = ext inp b' ↔ b = b' := by
    constructor
    · intro e; funext i; rw [← ext_inp hinj b i, e, ext_inp hinj]
    · intro e; rw [e]
  simp [this]

lemma circM_sum_one (p : ℕ) [NeZero p] {N : ℕ} (C : Circ n 0 0) (hwf : ∀ i ∈ C, i.WF)
    {inp : Fin N → Fin n} (hinj : Function.Injective inp) {k : ℕ} (out : Fin k → Fin n) :
    ∑ t' : ZMod p, circM p C inp out t' = 1 := by
  ext b b'
  rw [Matrix.sum_apply]
  simp only [circM]
  rw [Finset.sum_comm]
  have : ∀ c : Bits n, ∑ t' : ZMod p, (if decodeW p (fun j => c (out j)) = t' then
      star (amp C inp b c) * amp C inp b' c else 0) = star (amp C inp b c) * amp C inp b' c := by
    intro c
    rw [Finset.sum_ite_eq]; simp
  simp only [this]
  rw [amp_gram p C hwf hinj, Matrix.one_apply]

/-- The decoder of a circuit family: it is a positive operator valued measure. -/
noncomputable def circDecoder (p : ℕ) [NeZero p] {N n : ℕ} (circ : (Fin N → ZMod p) → Circ n 0 0)
    (hwf : ∀ k, ∀ i ∈ circ k, i.WF) {inp : Fin N → Fin n} (hinj : Function.Injective inp)
    {kk : ℕ} (out : Fin kk → Fin n) : LegG.Decoder p N where
  M := fun k t' => circM p (circ k) inp out t'
  psd := fun k t' => circM_psd p (circ k) inp out t'
  sum_one := fun k => circM_sum_one p (circ k) (hwf k) hinj out

lemma run_embed_eq {N : ℕ} (C : Circ n 0 0) (inp : Fin N → Fin n) (v : (Fin N → Bool) → ℂ) (c : Bits n) :
    run noOracle C (embed inp v) c = ∑ b, v b * amp C inp b c := by
  rw [embed_eq_sum, run_sum]
  simp [Finset.sum_apply, amp]

lemma normSq_cast (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
  rw [Complex.star_def, Complex.conj_mul']; push_cast; ring

lemma quad_circM (p : ℕ) [NeZero p] {N : ℕ} (C : Circ n 0 0) (inp : Fin N → Fin n)
    {k : ℕ} (out : Fin k → Fin n) (t' : ZMod p) (v : (Fin N → Bool) → ℂ) :
    star v ⬝ᵥ (circM p C inp out t' *ᵥ v) =
      ∑ c : Bits n, if decodeW p (fun j => c (out j)) = t' then
        ((‖run noOracle C (embed inp v) c‖ ^ 2 : ℝ) : ℂ) else 0 := by
  have h1 : ∀ c : Bits n, ((‖run noOracle C (embed inp v) c‖ ^ 2 : ℝ) : ℂ) =
      ∑ b, ∑ b', star (v b) * (star (amp C inp b c) * amp C inp b' c) * v b' := by
    intro c
    rw [normSq_cast, run_embed_eq, star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun b' _ => ?_))
    rw [star_mul']; ring
  have h2 : ∀ c : Bits n, (if decodeW p (fun j => c (out j)) = t' then
      ∑ b, ∑ b', star (v b) * (star (amp C inp b c) * amp C inp b' c) * v b' else 0) =
      ∑ b, ∑ b', if decodeW p (fun j => c (out j)) = t' then
        star (v b) * (star (amp C inp b c) * amp C inp b' c) * v b' else 0 := by
    intro c; split_ifs <;> simp
  simp only [h1, h2]
  simp only [dotProduct, Matrix.mulVec, circM, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
  simp only [mul_ite, ite_mul, mul_zero, zero_mul]
  symm
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b' _ => ?_)
  refine Finset.sum_congr rfl (fun c _ => ?_)
  split_ifs <;> ring

lemma sum_enc_outProbFrom {p : ℕ} [NeZero p] {k : ℕ} (C : Circ n 0 0) (out : Fin k → Fin n)
    (ψ : Bits n → ℂ) (t : ZMod p) :
    ∑ w : Bits k, (if Encodes w t then outProbFrom noOracle C out w ψ else 0) =
      ∑ c : Bits n, if Encodes (fun j => c (out j)) t then ‖run noOracle C ψ c‖ ^ 2 else 0 := by
  unfold outProbFrom
  have : ∀ w : Bits k, (if Encodes w t then ∑ c : Bits n, (if ∀ j, c (out j) = w j then
      ‖run noOracle C ψ c‖ ^ 2 else 0) else 0) = ∑ c : Bits n, if Encodes w t ∧ ∀ j, c (out j) = w j then
      ‖run noOracle C ψ c‖ ^ 2 else 0 := by
    intro w
    by_cases h : Encodes w t <;> simp [h]
  simp only [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Finset.sum_eq_single (fun j => c (out j))]
  · simp
  · intro w _ hw
    have : ¬ ∀ j, c (out j) = w j := fun h => hw (funext fun j => (h j).symm)
    simp [this]
  · simp

theorem circDecoder_success_ge (p : ℕ) [NeZero p] {N n : ℕ} (circ : (Fin N → ZMod p) → Circ n 0 0)
    (hwf : ∀ k, ∀ i ∈ circ k, i.WF) {inp : Fin N → Fin n} (hinj : Function.Injective inp)
    (out : Fin (Nat.clog 2 p) → Fin n) (t : ZMod p) :
    circSuccess p N n circ inp out t ≤ LegG.dihedralSuccess (circDecoder p circ hwf hinj out) t := by
  unfold circSuccess LegG.dihedralSuccess
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ => ?_)) (by positivity)
  rw [sum_enc_outProbFrom]
  have hq := quad_circM p (circ k) inp out t (LegG.tensorVec t k)
  have hre : (star (LegG.tensorVec t k) ⬝ᵥ ((circDecoder p circ hwf hinj out).M k t *ᵥ LegG.tensorVec t k)).re =
      ∑ c : Bits n, if decodeW p (fun j => c (out j)) = t then
        ‖run noOracle (circ k) (embed inp (LegG.tensorVec t k)) c‖ ^ 2 else 0 := by
    change (star (LegG.tensorVec t k) ⬝ᵥ (circM p (circ k) inp out t *ᵥ LegG.tensorVec t k)).re = _
    rw [hq, Complex.re_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    split_ifs
    · exact Complex.ofReal_re _
    · simp
  rw [hre]
  refine Finset.sum_le_sum (fun c _ => ?_)
  by_cases h : Encodes (fun j => c (out j)) t
  · rw [if_pos h, if_pos (encodes_imp_decodeW h)]
  · rw [if_neg h]; split_ifs <;> positivity

theorem circDecoder_success_eq (p : ℕ) [NeZero p] {N n : ℕ} (circ : (Fin N → ZMod p) → Circ n 0 0)
    (hwf : ∀ k, ∀ i ∈ circ k, i.WF) {inp : Fin N → Fin n} (hinj : Function.Injective inp)
    (out : Fin (Nat.clog 2 p) → Fin n) (t : ZMod p) (ht : t ≠ 0) :
    circSuccess p N n circ inp out t = LegG.dihedralSuccess (circDecoder p circ hwf hinj out) t := by
  refine le_antisymm (circDecoder_success_ge p circ hwf hinj out t) ?_
  unfold circSuccess LegG.dihedralSuccess
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ => ?_)) (by positivity)
  rw [sum_enc_outProbFrom]
  have hq := quad_circM p (circ k) inp out t (LegG.tensorVec t k)
  have hre : (star (LegG.tensorVec t k) ⬝ᵥ ((circDecoder p circ hwf hinj out).M k t *ᵥ LegG.tensorVec t k)).re =
      ∑ c : Bits n, if decodeW p (fun j => c (out j)) = t then
        ‖run noOracle (circ k) (embed inp (LegG.tensorVec t k)) c‖ ^ 2 else 0 := by
    change (star (LegG.tensorVec t k) ⬝ᵥ (circM p (circ k) inp out t *ᵥ LegG.tensorVec t k)).re = _
    rw [hq, Complex.re_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    split_ifs
    · exact Complex.ofReal_re _
    · simp
  rw [hre]
  refine Finset.sum_le_sum (fun c _ => ?_)
  by_cases h : decodeW p (fun j => c (out j)) = t
  · rw [if_pos h]
    rcases (decodeW_eq_iff _ t).1 h with h1 | ⟨h1, -⟩
    · rw [if_pos h1]
    · exact absurd h1 ht
  · rw [if_neg h]
    have : ¬ Encodes (fun j => c (out j)) t := fun he => h (encodes_imp_decodeW he)
    rw [if_neg this]

end U08W1
