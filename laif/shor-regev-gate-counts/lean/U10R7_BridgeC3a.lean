import U10R0_Iface

/-!
# Bridge from `U10C2.T1Stmt` to `U10C3a.Cor2Uniform`

Relabelling the qubits of the controlled modular multiplication circuits produced by
`U10C2.corollary2` places the control qubit at `p`, the target register at `m, ..., m + n - 1`
and the ancillas immediately behind it, leaving all other qubits unchanged.
-/

namespace U10R7

open U10C2 U10C3a

/-- Qubit relabelling placing control bit `0` at `p` and bits `i + 1` at `m + i`. -/
def relabel (p m : ℕ) : ℕ → ℕ
  | 0 => p
  | i + 1 => m + i

lemma relabel_injective {p m : ℕ} (hpm : p < m) : Function.Injective (relabel p m) := by
  intro a b hab
  cases a with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => simp only [relabel] at hab; omega
  | succ a =>
    cases b with
    | zero => simp only [relabel] at hab; omega
    | succ b => simp only [relabel] at hab; omega

/-- Translate a reversible gate of `U10C2.RG` to a classical `U10C3a.Gate` under relabelling `φ`. -/
def rgToGate (φ : ℕ → ℕ) : RG → Gate
  | .not t => .not (φ t)
  | .cnot c t => .cnot (φ c) (φ t)
  | .tof c₁ c₂ t => .toff (φ c₁) (φ c₂) (φ t)

lemma rgToGate_isClassical (φ : ℕ → ℕ) (g : RG) : (rgToGate φ g).IsClassical := by
  cases g <;> trivial

lemma rgToGate_step {φ : ℕ → ℕ} (hφ : Function.Injective φ) {mb : ℕ} {g : RG} (hg : g.Wf mb)
    {u w : ℕ → Bool} (huw : ∀ i < mb, u i = w (φ i)) :
    (∀ i < mb, g.run u i = (rgToGate φ g).cls w (φ i)) ∧
    (∀ k, (∀ i < mb, k ≠ φ i) → (rgToGate φ g).cls w k = w k) := by
  cases g with
  | not t =>
    have ht : t < mb := hg
    refine ⟨fun i hi => ?_, fun k hk => ?_⟩
    · by_cases hit : i = t
      · subst hit; simp [RG.run, rgToGate, Gate.cls, huw i hi]
      · have hne : φ i ≠ φ t := fun e => hit (hφ e)
        simp [RG.run, rgToGate, Gate.cls, hit, hne, huw i hi]
    · have hne : k ≠ φ t := hk t ht
      simp [rgToGate, Gate.cls, Function.update_of_ne hne]
  | cnot c t =>
    obtain ⟨hc, ht, hct⟩ := hg
    have hct' : φ c ≠ φ t := fun e => hct (hφ e)
    refine ⟨fun i hi => ?_, fun k hk => ?_⟩
    · by_cases hit : i = t
      · subst hit; simp [RG.run, rgToGate, Gate.cls, hct', huw c hc, huw i hi]
      · have hne : φ i ≠ φ t := fun e => hit (hφ e)
        simp [RG.run, rgToGate, Gate.cls, hct', hit, hne, huw i hi]
    · have hne : k ≠ φ t := hk t ht
      simp [rgToGate, Gate.cls, hct', Function.update_of_ne hne]
  | tof c₁ c₂ t =>
    obtain ⟨hc₁, hc₂, ht, _, h1t, h2t⟩ := hg
    have h1t' : φ c₁ ≠ φ t := fun e => h1t (hφ e)
    have h2t' : φ c₂ ≠ φ t := fun e => h2t (hφ e)
    refine ⟨fun i hi => ?_, fun k hk => ?_⟩
    · by_cases hit : i = t
      · subst hit; simp [RG.run, rgToGate, Gate.cls, h1t', h2t', huw c₁ hc₁, huw c₂ hc₂, huw i hi]
      · have hne : φ i ≠ φ t := fun e => hit (hφ e)
        simp [RG.run, rgToGate, Gate.cls, h1t', h2t', hit, hne, huw i hi]
    · have hne : k ≠ φ t := hk t ht
      simp [rgToGate, Gate.cls, h1t', h2t', Function.update_of_ne hne]

lemma rgToGate_run {φ : ℕ → ℕ} (hφ : Function.Injective φ) {mb : ℕ} :
    ∀ (C : List RG), (∀ g ∈ C, g.Wf mb) → ∀ (u w : ℕ → Bool), (∀ i < mb, u i = w (φ i)) →
      (∀ i < mb, runR C u i = fwd (C.map (rgToGate φ)) w (φ i)) ∧
      (∀ k, (∀ i < mb, k ≠ φ i) → fwd (C.map (rgToGate φ)) w k = w k)
  | [], _, _, _, huw => ⟨huw, fun _ _ => rfl⟩
  | g :: C, hC, u, w, huw => by
    have hg := hC g (by simp)
    have hC' : ∀ g' ∈ C, g'.Wf mb := fun g' hg' => hC g' (by simp [hg'])
    obtain ⟨h1, h2⟩ := rgToGate_step hφ hg huw
    obtain ⟨ih1, ih2⟩ := rgToGate_run hφ C hC' (g.run u) ((rgToGate φ g).cls w) h1
    refine ⟨?_, ?_⟩
    · intro i hi
      simpa [runR, fwd, List.map_cons, List.foldl_cons] using ih1 i hi
    · intro k hk
      simpa [fwd, List.map_cons, List.foldl_cons, h2 k hk] using ih2 k hk

/-- Bridge from `U10C2.T1Stmt` to `U10C3a.Cor2Uniform`. -/
theorem cor2uniform_of_t1 (hT : T1Stmt) : Cor2Uniform := by
  intro ε hε
  let ε' : ℝ := min ε (1 / 2)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  have hε'2 : ε' ≤ 1 / 2 := min_le_right _ _
  have hε'le : ε' ≤ ε := min_le_left _ _
  obtain ⟨K, hK1, n0, hn06, hCor2⟩ := U10C2.corollary2 hT ε' hε' hε'2
  refine ⟨144 * K + 487, (n0 : ℝ), by linarith, ?_⟩
  intro n N b m p hn0 hN1 hN2 hcop hpm
  have hnn0 : n0 ≤ n := by exact_mod_cast hn0
  have hn6 : 6 ≤ n := le_trans hn06 hnn0
  obtain ⟨C, mb, hWf, hmb, _, hLen, hRun⟩ := (hCor2 n hnn0).2 N b hN1 hN2 hcop
  let φ := relabel p m
  have hφ : Function.Injective φ := relabel_injective hpm
  let s : ℕ := mb - (n + 1)
  refine ⟨s, C.map (rgToGate φ), ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, _, rfl⟩ := List.mem_map.mp hg
    exact rgToGate_isClassical φ g0
  · rw [List.length_map]
    have hlog1 : 1 ≤ Real.log n := one_le_log_nat (by omega)
    have hrpow_le : Real.log n ^ (1 / 2 + ε') ≤ Real.log n ^ (1 / 2 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
    have hn0' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (C.length : ℝ) ≤ (144 * K + 487) * Lb n ε' := hLen
      _ = (144 * K + 487) * n * Real.log n ^ (1 / 2 + ε') := by unfold Lb; ring
      _ ≤ (144 * K + 487) * n * Real.log n ^ (1 / 2 + ε) :=
          mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg (by linarith) hn0')
  · intro w hanc hyN
    let u := regsB n (w p) (num w m n) 0
    have huw : ∀ i < mb, u i = w (φ i) := by
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0; simp [u, regsB, φ, relabel]
      by_cases hin : i ≤ n
      · have hpos : 1 ≤ i := by omega
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have hj : j < n := by omega
        simp only [u, regsB, hi0, ite_false, hin, ite_true, Nat.add_sub_cancel, φ, relabel]
        exact testBit_num w m n j hj
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have hj1 : m + n ≤ m + j := by omega
        have hj2 : m + j < m + n + s := by omega
        have hw0 : w (m + j) = false := hanc (m + j) hj1 hj2
        simp only [u, regsB, hi0, ite_false, hin, φ, relabel, hw0]
        split_ifs <;> simp
    obtain ⟨hIn, hOut⟩ := rgToGate_run hφ C hWf u w huw
    have hres := hRun (w p) (num w m n) hyN
    have hval : (bif w p then b * num w m n % N else num w m n) =
        (b ^ (if w p then 1 else 0) * num w m n) % N := by
      cases w p
      · simp [Nat.mod_eq_of_lt hyN]
      · simp
    funext k
    by_cases hkp : k = p
    · subst hkp
      have h0 := hIn 0 (by omega)
      rw [hres] at h0
      have hne : ¬ (m ≤ k ∧ k < m + n) := by omega
      rw [setNum_of_not_mem w hne]
      simpa [φ, relabel, regsB] using h0.symm
    by_cases hkm : m ≤ k ∧ k < m + n
    · have hi : k - m + 1 < mb := by omega
      have h1 := hIn (k - m + 1) hi
      rw [hres] at h1
      have hφk : φ (k - m + 1) = k := by simp [φ, relabel]; omega
      rw [hφk] at h1
      rw [setNum_of_mem w hkm, ← hval, ← h1]
      have hle : k - m + 1 ≤ n := by omega
      simp [regsB, hle]
    by_cases hka : m + n ≤ k ∧ k < m + n + s
    · have hi : k - m + 1 < mb := by omega
      have h1 := hIn (k - m + 1) hi
      rw [hres] at h1
      have hφk : φ (k - m + 1) = k := by simp [φ, relabel]; omega
      rw [hφk] at h1
      rw [setNum_of_not_mem w hkm, hanc k hka.1 hka.2, ← h1]
      have hne0 : k - m + 1 ≠ 0 := by omega
      have hnle : ¬ k - m + 1 ≤ n := by omega
      simp only [regsB, hne0, ite_false, hnle]
      split_ifs <;> simp
    · rw [setNum_of_not_mem w hkm]
      refine hOut k ?_
      intro i hi hkφ
      cases i with
      | zero => exact hkp (by simpa [φ, relabel] using hkφ)
      | succ j =>
        simp only [φ, relabel] at hkφ
        by_cases hjn : j < n
        · exact hkm ⟨by omega, by omega⟩
        · exact hka ⟨by omega, by omega⟩

end U10R7
