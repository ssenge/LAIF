import SmallCut.Round

/-!
# The certificate by rounds (Theorems 1, 2 and 3)
-/

open Classical
open scoped ENNReal

namespace SmallCut

open QueryModel QueryModel.Prog

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The union of the first `i` forests. -/
def Un (Fs : ℕ → SimpleGraph V) (i : ℕ) : SimpleGraph V := (Finset.range i).sup Fs

theorem Un_adj {Fs : ℕ → SimpleGraph V} {i : ℕ} {a b : V} :
    (Un Fs i).Adj a b ↔ ∃ j < i, (Fs j).Adj a b := by
  induction i with
  | zero => simp [Un]
  | succ n ih =>
    unfold Un at ih ⊢
    rw [Finset.range_add_one, Finset.sup_insert, SimpleGraph.sup_adj, ih]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · exact ⟨n, by omega, h⟩
      · exact ⟨j, by omega, h⟩
    · rintro ⟨j, hj, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact Or.inr ⟨j, hj, h⟩
      · exact Or.inl h

theorem Un_congr {Fs Fs' : ℕ → SimpleGraph V} {i : ℕ} (h : ∀ j < i, Fs j = Fs' j) :
    Un Fs i = Un Fs' i :=
  Finset.sup_congr rfl fun j hj => h j (Finset.mem_range.1 hj)

/-- `F_1, …, F_m` are maximal spanning forests of `G` minus the earlier ones. -/
structure Forests (G : SimpleGraph V) (Fs : ℕ → SimpleGraph V) (m : ℕ) : Prop where
  forest : ∀ i < m, Forest G (Un Fs i) (Fs i)
  rest : ∀ i, m ≤ i → Fs i = ⊥

theorem Forests.zero (G : SimpleGraph V) : Forests G (fun _ => ⊥) 0 :=
  ⟨fun i h => absurd h (Nat.not_lt_zero i), fun _ _ => rfl⟩

theorem Forests.succ {G : SimpleGraph V} {Fs : ℕ → SimpleGraph V} {m : ℕ} {F : SimpleGraph V}
    (h : Forests G Fs m) (hF : Forest G (Un Fs m) F) : Forests G (Function.update Fs m F) (m + 1) := by
  have hun : ∀ i ≤ m, Un (Function.update Fs m F) i = Un Fs i := fun i hi =>
    Un_congr fun j hj => Function.update_of_ne (by omega) _ _
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
    · rw [hun i hi'.le, Function.update_of_ne (by omega)]; exact h.forest i hi'
    · rw [hun i le_rfl, Function.update_self]; exact hF
  · rw [Function.update_of_ne (by omega)]; exact h.rest i (by omega)

theorem Forests.le {G : SimpleGraph V} {Fs : ℕ → SimpleGraph V} {m i : ℕ} (h : Forests G Fs m)
    (hi : i ≤ m) : Un Fs i ≤ G := by
  intro a b hab
  obtain ⟨j, hj, hab⟩ := Un_adj.1 hab
  exact (h.forest j (by omega)).le hab

theorem Forests.degsum {G : SimpleGraph V} {Fs : ℕ → SimpleGraph V} {m i : ℕ} (h : Forests G Fs m)
    (hi : i ≤ m) : ∑ v, hd (Un Fs i) v ≤ 2 * Fintype.card V * i := by
  have h1 : ∀ v, hd (Un Fs i) v ≤ ∑ j ∈ Finset.range i, hd (Fs j) v := by
    intro v
    unfold hd
    refine le_trans (Finset.card_le_card (t := (Finset.range i).biUnion fun j =>
      Finset.univ.filter ((Fs j).Adj v)) fun x hx => ?_) Finset.card_biUnion_le
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range] at hx ⊢
    exact Un_adj.1 hx
  refine le_trans (Finset.sum_le_sum fun v _ => h1 v) ?_
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_card_nsmul _ _ (2 * Fintype.card V) fun j hj => ?_) ?_
  · exact (h.forest j (by have := Finset.mem_range.1 hj; omega)).degsum
  · rw [Finset.card_range, smul_eq_mul, mul_comm]

/-! ## The programs -/

/-- Query the degrees. -/
noncomputable def askDeg : List V → (V → ℕ) → Prog (Qr V) Rs (V → ℕ)
  | [], dg => Prog.pure dg
  | v :: l, dg => Prog.query (.deg v) fun d => askDeg l (Function.update dg v (show ℕ from d))

/-- Rounds `i, i+1, …` until `stop` holds of the union, at most `f` of them. -/
noncomputable def rounds (stop : SimpleGraph V → ℕ → Prop) (dg : V → ℕ) (ℓ : ℕ) :
    ℕ → ℕ → (ℕ → SimpleGraph V) → Known V → Prog (Qr V) Rs (ℕ × (ℕ → SimpleGraph V))
  | 0, i, Fs, _ => Prog.pure (i, Fs)
  | f + 1, i, Fs, known =>
    (round (Un Fs i) dg ℓ known).bind fun r =>
      if stop (Un (Function.update Fs i r.1) (i + 1)) (i + 1) then
        Prog.pure (i + 1, Function.update Fs i r.1)
      else rounds stop dg ℓ f (i + 1) (Function.update Fs i r.1) r.2

/-- The exponent of the error of one search: it fails with probability at most `2^(-ell n)`. -/
def ell (n : ℕ) : ℕ := 4 * Nat.clog 2 n + 8

/-- Query all degrees, then run at most `k` rounds. -/
noncomputable def certProg (stop : SimpleGraph V → ℕ → Prop) (k : ℕ) :
    Prog (Qr V) Rs (ℕ × (ℕ → SimpleGraph V)) :=
  (askDeg Finset.univ.toList fun _ => 0).bind fun dg =>
    rounds stop dg (ell (Fintype.card V)) k 0 (fun _ => ⊥) (fun _ => none)

section
variable {c : ℕ} {arr : V → List V} {ans : (q : Qr V) → PMF (Rs q)} {G : SimpleGraph V}

theorem askDeg_det (O : Oracle c arr ans) :
    ∀ (l : List V) (dg : V → ℕ), Det ans qc (askDeg l dg) (fun dg' n =>
      (∀ v, v ∈ l → dg' v = (arr v).length) ∧ (∀ v, v ∉ l → dg' v = dg v) ∧ n = l.length) := by
  intro l
  induction l with
  | nil => intro dg; exact Det.pure ⟨by simp, by simp, rfl⟩
  | cons a l ih =>
    intro dg
    refine Det.query _ (O.deg a) ((ih _).mono' fun dg' n ⟨h1, h2, h3⟩ => ?_)
    refine ⟨fun v hv => ?_, fun v hv => ?_, by simp [h3, qc]⟩
    · by_cases hl : v ∈ l
      · exact h1 v hl
      · obtain rfl : v = a := by simpa [hl] using hv
        rw [h2 v hl, Function.update_self]
    · simp only [List.mem_cons, not_or] at hv
      rw [h2 v hv.2, Function.update_of_ne hv.1]

theorem askAll_det (O : Oracle c arr ans) :
    Det ans qc (askDeg (Finset.univ : Finset V).toList fun _ => 0) (fun dg n =>
      dg = (fun v => (arr v).length) ∧ n = Fintype.card V) := by
  refine (askDeg_det O _ _).mono' fun dg n ⟨h1, _, h3⟩ => ?_
  exact ⟨funext fun v => h1 v (by simp), by simp [h3]⟩

/-- The queries of round `i` without the holes. -/
noncomputable def roundB (c ℓ n i : ℕ) : ℝ := n + 4 * c * ℓ * (n + n * Real.sqrt (2 * i))

theorem roundB_nonneg (c ℓ n i : ℕ) : 0 ≤ roundB c ℓ n i := by unfold roundB; positivity

theorem rounds_tri (O : Oracle c arr ans) (hL : Lists G arr) (stop : SimpleGraph V → ℕ → Prop) (ℓ M : ℕ)
    (f : ℕ) : ∀ i Fs known, Forests G Fs i → KnownOK arr known → i < M ∨ f = 0 → i ≤ M → M ≤ i + f →
      ((∀ Fs', Forests G Fs' M → stop (Un Fs' M) M) ∨ M = i + f) →
      Tri ans qc (rounds stop (fun v => (arr v).length) ℓ f i Fs known) (fun r n =>
        r.1 ≤ M ∧ Forests G r.2 r.1 ∧ (stop (Un r.2 r.1) r.1 ∨ r.1 = i + f) ∧
        (n : ℝ) + holes (Un Fs i) known ≤ ∑ v, (hd (Un r.2 r.1) v : ℝ)
          + ∑ j ∈ Finset.Ico i M, roundB c ℓ (Fintype.card V) j)
        (((M - i) * Fintype.card V : ℕ) * (2⁻¹ : ℝ≥0∞) ^ ℓ) := by
  induction f with
  | zero =>
    intro i Fs known hF hk _ hiM hMf _
    refine Tri.pure ⟨hiM, hF, Or.inr rfl, ?_⟩ _
    have h1 : (holes (Un Fs i) known : ℝ) ≤ ∑ v, (hd (Un Fs i) v : ℝ) := by
      exact_mod_cast holes_le (Un Fs i) known
    have h2 := Finset.sum_nonneg (s := Finset.Ico i M) fun j _ => roundB_nonneg c ℓ (Fintype.card V) j
    simp only [Nat.cast_zero, zero_add]; linarith
  | succ f ih =>
    intro i Fs known hF hk hiM0 hiM hMf hstop
    have hiM' : i < M := by omega
    have hsplit : ((((M - i) * Fintype.card V : ℕ)) : ℝ≥0∞) * (2⁻¹) ^ ℓ
        = (Fintype.card V : ℝ≥0∞) * (2⁻¹) ^ ℓ
          + (((M - (i + 1)) * Fintype.card V : ℕ) : ℝ≥0∞) * (2⁻¹) ^ ℓ := by
      rw [← add_mul, ← Nat.cast_add]
      congr 2
      rw [show M - i = (M - (i + 1)) + 1 by omega, add_mul, one_mul, add_comm]
    rw [rounds, hsplit]
    refine Tri.bind (round_tri O hL (hF.le le_rfl) ℓ known hk) ?_
    rintro ⟨F, known'⟩ n1 ⟨hFo, hk', hn1⟩
    simp only at hFo hk' hn1 ⊢
    have hF' := hF.succ hFo
    have hun : Un (Function.update Fs i F) i = Un Fs i :=
      Un_congr fun j hj => Function.update_of_ne (by omega) _ _
    have hmono : holes (Un Fs i) known' ≤ holes (Un (Function.update Fs i F) (i + 1)) known' := by
      refine holes_mono ?_ _
      rw [← hun]
      exact Finset.sup_mono (Finset.range_mono (by omega))
    have hB : (n1 : ℝ) + holes (Un Fs i) known ≤ holes (Un Fs i) known'
        + roundB c ℓ (Fintype.card V) i := by
      have hdeg : ∑ v, (hd (Un Fs i) v : ℝ) ≤ 2 * Fintype.card V * i := by
        exact_mod_cast hF.degsum le_rfl
      have hs : Real.sqrt (Fintype.card V * ∑ v, (hd (Un Fs i) v : ℝ))
          ≤ Fintype.card V * Real.sqrt (2 * i) := by
        rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
        have := mul_le_mul_of_nonneg_left hdeg (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
        nlinarith
      have := mul_le_mul_of_nonneg_left (add_le_add_right hs (Fintype.card V : ℝ))
        (show (0 : ℝ) ≤ 4 * c * ℓ by positivity)
      unfold roundB; linarith
    have hIco := Finset.sum_eq_sum_Ico_succ_bot hiM' (roundB c ℓ (Fintype.card V))
    have hmonoR : (holes (Un Fs i) known' : ℝ)
        ≤ holes (Un (Function.update Fs i F) (i + 1)) known' := by exact_mod_cast hmono
    split_ifs with hs
    · have hrest : (0 : ℝ) ≤ ∑ j ∈ Finset.Ico (i + 1) M, roundB c ℓ (Fintype.card V) j :=
        Finset.sum_nonneg fun j _ => roundB_nonneg _ _ _ _
      refine Tri.pure ⟨by dsimp only; omega, hF', Or.inl hs, ?_⟩ _
      have h1 : (holes (Un (Function.update Fs i F) (i + 1)) known' : ℝ)
          ≤ ∑ v, (hd (Un (Function.update Fs i F) (i + 1)) v : ℝ) := by
        exact_mod_cast holes_le _ _
      rw [hIco]
      dsimp only
      push_cast
      linarith
    · have hi1 : i + 1 < M ∨ f = 0 := by
        rcases hstop with h | h
        · left
          by_contra hc
          have : M = i + 1 := by omega
          subst this
          exact hs (h _ hF')
        · omega
      have hstop' : (∀ Fs', Forests G Fs' M → stop (Un Fs' M) M) ∨ M = i + 1 + f := by
        rcases hstop with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
      refine (ih (i + 1) _ known' hF' hk' hi1 (by omega) (by omega) hstop').mono ?_ le_rfl
      intro r n2 ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, by rwa [show i + (f + 1) = i + 1 + f by omega], ?_⟩
      rw [hIco]
      push_cast
      linarith

/-- The query bound for `M` rounds. -/
noncomputable def certB (c n M : ℕ) : ℝ :=
  (120 * c + 4) * n * (M * Real.sqrt M) * Nat.clog 2 n

theorem certB_mono (c n : ℕ) {M M' : ℕ} (h : M ≤ M') : certB c n M ≤ certB c n M' := by
  unfold certB
  have : (M : ℝ) ≤ M' := by exact_mod_cast h
  gcongr

theorem cert_arith (c n M : ℕ) (hn : 2 ≤ n) (hM : 1 ≤ M) :
    (n : ℝ) + ∑ j ∈ Finset.Ico 0 M, roundB c (ell n) n j + 2 * n * M ≤ certB c n M := by
  have hlog : (1 : ℝ) ≤ Nat.clog 2 n := by
    exact_mod_cast Nat.clog_pos (by norm_num : 1 < 2) hn
  have hl : (ell n : ℝ) ≤ 12 * Nat.clog 2 n := by
    unfold ell; push_cast; linarith
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hs1 : (1 : ℝ) ≤ Real.sqrt M := by rwa [Real.one_le_sqrt]
  have hs2 : Real.sqrt (2 * M) ≤ 3 / 2 * Real.sqrt M := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have hsum : ∑ j ∈ Finset.Ico 0 M, roundB c (ell n) n j
      ≤ M * (n + 4 * c * ell n * (n + n * Real.sqrt (2 * M))) := by
    refine le_trans (Finset.sum_le_card_nsmul _ _
      (n + 4 * c * ell n * (n + n * Real.sqrt (2 * M))) fun j hj => ?_) (le_of_eq (by simp; ring))
    unfold roundB
    have : (j : ℝ) ≤ M := by exact_mod_cast (Finset.mem_Ico.1 hj).2.le
    gcongr
  have h1 : (n : ℝ) + n * Real.sqrt (2 * M) ≤ 5 / 2 * (n * Real.sqrt M) := by
    have := mul_le_mul_of_nonneg_left hs2 (Nat.cast_nonneg (α := ℝ) n)
    have := mul_le_mul_of_nonneg_left hs1 (Nat.cast_nonneg (α := ℝ) n)
    linarith
  have h2 : 4 * c * ell n * (n + n * Real.sqrt (2 * M))
      ≤ 120 * c * Nat.clog 2 n * (n * Real.sqrt M) := by
    have h3 : (4 * c * ell n : ℝ) ≤ 48 * c * Nat.clog 2 n := by
      have := mul_le_mul_of_nonneg_left hl (show (0 : ℝ) ≤ 4 * c by positivity)
      linarith
    refine le_trans (mul_le_mul h3 h1 (by positivity) (by positivity)) (le_of_eq (by ring))
  have h4 : (n : ℝ) ≤ n * (M * Real.sqrt M) := by
    have h5 : (1 : ℝ) ≤ M * Real.sqrt M := one_le_mul_of_one_le_of_one_le hMr hs1
    nlinarith [mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) n)]
  have h6 : (n : ℝ) * M ≤ n * (M * Real.sqrt M) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hs1) (by positivity)
  have h7 : (n : ℝ) * (M * Real.sqrt M) ≤ n * (M * Real.sqrt M) * Nat.clog 2 n :=
    le_mul_of_one_le_right (by positivity) hlog
  have h8 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) M)
  unfold certB
  nlinarith

theorem err_le (n a : ℕ) (hn : 2 ≤ n) (ha : a ≤ n * n) :
    (a : ℝ≥0∞) * (2⁻¹) ^ ell n ≤ 256⁻¹ := by
  have h1 : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
  have h2 : a * 256 ≤ 2 ^ ell n := by
    unfold ell
    rw [pow_add, mul_comm 4, pow_mul]
    refine Nat.mul_le_mul (le_trans ha (le_trans ?_ (Nat.pow_le_pow_left h1 4))) (by norm_num)
    calc n * n = n ^ 2 := by ring
      _ ≤ n ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [← ENNReal.inv_pow, ← div_eq_mul_inv]
  refine ENNReal.div_le_of_le_mul ?_
  rw [mul_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  exact_mod_cast h2

/-- **Rounds.** At most `M` rounds, correct forests, and at most `certB c n M` queries. -/
theorem certProg_tri (O : Oracle c arr ans) (hL : Lists G arr) (stop : SimpleGraph V → ℕ → Prop)
    (k M : ℕ) (hn : 2 ≤ Fintype.card V) (hM1 : 1 ≤ M) (hMk : M ≤ k) (hMn : M ≤ Fintype.card V)
    (hstop : (∀ Fs, Forests G Fs M → stop (Un Fs M) M) ∨ M = k) :
    Tri ans qc (certProg stop k) (fun r n => r.1 ≤ M ∧ Forests G r.2 r.1 ∧
      (stop (Un r.2 r.1) r.1 ∨ r.1 = k) ∧ (n : ℝ) ≤ certB c (Fintype.card V) M) 256⁻¹ := by
  unfold certProg
  refine Det.bind_tri (askAll_det O) fun dg n0 ⟨hdg, hn0⟩ => ?_
  subst hdg
  have h := rounds_tri O hL stop (ell (Fintype.card V)) M k 0 (fun _ => ⊥) (fun _ => none)
    (Forests.zero G) (fun _ _ _ h => by cases h) (Or.inl (by omega)) (Nat.zero_le _) (by omega)
    (by simpa using hstop)
  refine h.mono ?_ (err_le _ _ hn (by simpa using Nat.mul_le_mul_right _ hMn))
  intro r n ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, by simpa using h3, ?_⟩
  have hdeg : ∑ v, (hd (Un r.2 r.1) v : ℝ) ≤ 2 * Fintype.card V * M := by
    have := le_trans (h2.degsum le_rfl) (Nat.mul_le_mul_left _ h1)
    exact_mod_cast this
  have h5 := cert_arith c (Fintype.card V) M hn hM1
  have h6 : (0 : ℝ) ≤ holes (Un (fun _ => (⊥ : SimpleGraph V)) 0) (fun _ => none) := Nat.cast_nonneg _
  subst hn0
  push_cast
  linarith

end

end SmallCut
