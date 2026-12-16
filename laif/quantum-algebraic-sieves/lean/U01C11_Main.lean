import U01C11_Search
import U01C11_Marked
import U01C11_Reflect

/-!
# Generic cost of a run of the sieve: reversible circuit and bounded-error search

A run is given by a decoder circuit and a family of term circuits (`RunData`). Its value is `1`
when the bitwise exclusive-or of the `2^L` term values is non-zero. The search space is
`(Fin b1 → Bool) × (Fin q → Bool)`: the first part is reduced modulo `M` to a partition index and
the second part is a vector of field values.

The cited properties of the search with an unknown number of marked items are the hypotheses
`BBHT_L2` and `BBHT_T3`.
-/

namespace U01C11

open MeasureTheory ENNReal

/-- Binary value of a bit string as an element of `Fin (2^b)`. -/
def bitsEquiv (b : ℕ) : (Fin b → Bool) ≃ Fin (2 ^ b) :=
  (Equiv.arrowCongr (Equiv.refl (Fin b)) finTwoEquiv.symm).trans finFunctionFinEquiv

/-- The register content for a partition part `s1` and a field part `s2`. -/
def embed (b1 q : ℕ) (s1 : Fin b1 → Bool) (s2 : Fin q → Bool) : ℕ → Bool := fun j =>
  if h : j < b1 then s1 ⟨j, h⟩ else if h' : j - b1 < q then s2 ⟨j - b1, h'⟩ else false

/-- Gates of one amplification iteration (oracle and reflection) in terms of the run data. -/
def Gf (D : RunData) (sdec : ℕ) : ℕ :=
  2 ^ (D.L + 1) * (4 * D.st + D.r) + 8 * sdec + 2 * D.ρ + 8 * D.r + 1

theorem iteration_gates (D : RunData) (sdec : ℕ) (hd : D.Dec.size ≤ sdec)
    (hT : ∀ m, (D.T m).size ≤ D.st) (hb : 3 ≤ D.b) :
    D.oracle.length + (reflect D.b hb).length ≤ Gf D sdec + 6 * D.b := by
  have := D.oracle_length sdec hd hT
  have := reflect_length D.b hb
  unfold Gf; omega

/-- Cost of the classical check of a measured item (decode, sum, test). -/
def checkCost (D : RunData) (sdec : ℕ) : ℕ := sdec + 2 ^ D.L * (D.st + D.r) + 2 * D.r

theorem checkCost_le (D : RunData) (sdec : ℕ) : checkCost D sdec ≤ Gf D sdec := by
  unfold checkCost Gf
  have h1 : 1 ≤ 2 ^ D.L := Nat.one_le_two_pow
  have h2 : 2 ^ (D.L + 1) = 2 * 2 ^ D.L := by ring
  rw [h2]
  nlinarith

/-- A round with `j` iterations: preparation, `j` iterations, measurement and the check. -/
theorem round_cost (D : RunData) (sdec : ℕ) (j : ℕ) :
    D.b + j * (Gf D sdec + 6 * D.b) + D.b + checkCost D sdec ≤ (j + 1) * (Gf D sdec + 6 * D.b) := by
  have := checkCost_le D sdec
  nlinarith

/-- Total cost of the cut-off trials: `K` trials of at most `B` units plus the `K` samples. -/
theorem total_cost_le (K : ℕ) (P : ℝ) (hP : 0 < P) (hP1 : P ≤ 1) (c : ℝ) (hc : 0 ≤ c) :
    (K : ℝ) * (((⌈40 / Real.sqrt P⌉₊ : ℕ) : ℝ) + 1) * c ≤ 42 * K * c / Real.sqrt P := by
  have hs : 0 < Real.sqrt P := Real.sqrt_pos.2 hP
  have hs1 : Real.sqrt P ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hP1
  have h1 : (1 : ℝ) ≤ 1 / Real.sqrt P := by rw [le_div_iff₀ hs]; linarith
  have h2 : (⌈40 / Real.sqrt P⌉₊ : ℝ) < 40 / Real.sqrt P + 1 := Nat.ceil_lt_add_one (by positivity)
  have h3 : (⌈40 / Real.sqrt P⌉₊ : ℝ) + 1 ≤ 42 / Real.sqrt P := by
    have : 42 / Real.sqrt P = 40 / Real.sqrt P + 2 / Real.sqrt P := by ring
    have : 2 ≤ 2 / Real.sqrt P := by
      rw [le_div_iff₀ hs]; linarith
    linarith
  calc (K : ℝ) * (((⌈40 / Real.sqrt P⌉₊ : ℕ) : ℝ) + 1) * c ≤ K * (42 / Real.sqrt P) * c := by gcongr
    _ = 42 * K * c / Real.sqrt P := by ring


theorem placed_touch (C : BCircuit) (base m pool pm : ℕ) (hm : C.u + C.width = m)
    (hpool : base + m ≤ pool) (hsz : C.size ≤ pm) :
    ∀ g ∈ C.rev.map (RGate.map (placeσ base m pool)), ∀ j, g.touches j → j < pool + pm := by
  intro g hg j hj
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  obtain ⟨j', hj', rfl⟩ := RGate.touches_map _ g' j hj
  have := C.rev_touch g' hg' j' hj'
  unfold placeσ
  split_ifs <;> omega

/-- All wires touched by the oracle lie below `b + ρ + r + 1 + pm`, where `pm` bounds the sizes
of the decoder, of the term circuits and of the test circuit `2 r`. -/
theorem oracle_wires (D : RunData) (pm : ℕ) (hd : D.Dec.size ≤ pm) (ht : ∀ m, (D.T m).size ≤ pm)
    (hzr : 2 * D.r ≤ pm) :
    ∀ g ∈ D.oracle, ∀ j, g.touches j → j < D.b + D.ρ + D.r + 1 + pm := by
  have hpre : ∀ g ∈ D.pre, ∀ j, g.touches j → j < D.pool0 + pm := by
    intro g hg j hj
    simp only [RunData.pre, List.mem_append, RunData.sumG, List.mem_flatMap] at hg
    rcases hg with hg | ⟨m, _, hg⟩
    · exact placed_touch D.Dec (0) (D.b + D.ρ) D.pool0 pm (by rw [D.hDu, D.hDw])
        (by unfold RunData.pool0; omega) hd g hg j hj
    · exact placed_touch (D.T m) D.b (D.ρ + D.r) D.pool0 pm (by rw [D.hTu, D.hTw])
        (by unfold RunData.pool0; omega) (ht m) g hg j hj
  intro g hg j hj
  simp only [RunData.oracle, List.mem_append, List.mem_reverse] at hg
  have h0 : D.pool0 = D.b + D.ρ + D.r + 1 := rfl
  rcases hg with (hg | hg) | hg
  · have := hpre g hg j hj; omega
  · exact (by
      have := placed_touch (nzCirc D.r D.hr) (D.b + D.ρ) (D.r + 1) D.pool0 pm rfl
        (by unfold RunData.pool0; omega) (by rw [nzCirc_size]; exact hzr) g hg j hj
      omega)
  · have := hpre g hg j hj; omega


/-- The search space: partition part and field part. -/
abbrev Sp (b1 q : ℕ) := (Fin b1 → Bool) × (Fin q → Bool)

theorem card_marked {b1 q M : ℕ} (hM : 0 < M) {A : Type} [Fintype A] [DecidableEq A]
    (e : (Fin q → Bool) ≃ A) (f : Fin M → A → Bool) (mk : Sp b1 q → Bool)
    (hmk : ∀ s1 s2, mk (s1, s2) =
      f ⟨((bitsEquiv b1 s1 : Fin _) : ℕ) % M, Nat.mod_lt _ hM⟩ (e s2)) :
    {x | mk x = true}.ncard =
      (Finset.univ.filter (fun p : Fin (2 ^ b1) × A =>
        f ⟨p.1.val % M, Nat.mod_lt _ hM⟩ p.2 = true)).card := by
  classical
  rw [Set.ncard_eq_toFinset_card' {x | mk x = true}]
  refine Finset.card_equiv ((bitsEquiv b1).prodCongr e) ?_
  intro x
  obtain ⟨s1, s2⟩ := x
  simp [hmk]

theorem card_space (b1 q : ℕ) {A : Type} [Fintype A] (e : (Fin q → Bool) ≃ A) :
    Fintype.card (Sp b1 q) = 2 ^ b1 * Fintype.card A := by
  rw [Fintype.card_prod, ← Fintype.card_congr e]
  simp [Fintype.card_fun]


theorem half_pow_le (δ : ℝ) (hδ : 0 < δ) :
    ((1 : ℝ) / 2) ^ ⌈Real.logb 2 (2 / δ)⌉₊ ≤ δ / 2 := by
  set K := ⌈Real.logb 2 (2 / δ)⌉₊ with hK
  have h1 : Real.logb 2 (2 / δ) ≤ K := Nat.le_ceil _
  have h2 : 2 / δ ≤ (2 : ℝ) ^ K := by
    calc 2 / δ = (2 : ℝ) ^ (Real.logb 2 (2 / δ)) :=
          (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
      _ ≤ (2 : ℝ) ^ (K : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      _ = (2 : ℝ) ^ K := Real.rpow_natCast _ _
  rw [one_div, inv_pow, inv_le_comm₀ (by positivity) (by positivity)]
  rw [div_le_iff₀ hδ] at h2
  rw [inv_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- **Generic cost of a run of the sieve.** -/
theorem C11
    (D : RunData) (sdec : ℕ) (hd : D.Dec.size ≤ sdec) (hT : ∀ m, (D.T m).size ≤ D.st)
    (b1 q M : ℕ) (hb : D.b = b1 + q) (hb3 : 3 ≤ D.b) (hM : 0 < M) (hMK : M ≤ 2 ^ b1)
    {A : Type} [Fintype A] [DecidableEq A] (e : (Fin q → Bool) ≃ A) (f : Fin M → A → Bool)
    (hrun : ∀ s1 s2, D.fval (embed b1 q s1 s2) =
      f ⟨((bitsEquiv b1 s1 : Fin _) : ℕ) % M, Nat.mod_lt _ hM⟩ (e s2))
    (hasSol : Prop) (P : ℝ) (hP : 0 < P) (hP1 : P ≤ 1)
    (H1 : ¬ hasSol → ∀ π a, f π a = false)
    (H2 : hasSol → ∃ Adm : Finset (Fin M), P * M ≤ Adm.card ∧ ∀ π ∈ Adm,
      Fintype.card A ≤ 2 * (Finset.univ.filter (fun a => f π a = true)).card)
    (δ : ℝ) (hδ : 0 < δ)
    {Ω : Type} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (R G : Ω → ℕ) (item : Ω → Sp b1 q)
    (hitem : hasSol → ∀ ω, D.fval (embed b1 q (item ω).1 (item ω).2) = true)
    (hproc : 4 * {x : Sp b1 q | D.fval (embed b1 q x.1 x.2) = true}.ncard ≤
        3 * Fintype.card (Sp b1 q) →
      BBHT_L2 (Fintype.card (Sp b1 q)) {x : Sp b1 q | D.fval (embed b1 q x.1 x.2) = true}.ncard μ R ∧
      BBHT_T3 (Fintype.card (Sp b1 q)) {x : Sp b1 q | D.fval (embed b1 q x.1 x.2) = true}.ncard μ G) :
    let mk : Sp b1 q → Bool := fun x => D.fval (embed b1 q x.1 x.2)
    let K := ⌈Real.logb 2 (2 / δ)⌉₊
    let B := ⌈40 / Real.sqrt P⌉₊
    -- (a) soundness
    (¬ hasSol → ∀ (x : Fin K → Sp b1 q) (w : Fin K → Ω),
        ¬ Accept K B mk (fun ω => R ω + G ω) item x w) ∧
    -- (b) completeness
    (hasSol →
      ((Measure.pi fun _ : Fin K => unifX (Sp b1 q)).prod (Measure.pi fun _ : Fin K => μ))
        {p | ¬ Accept K B mk (fun ω => R ω + G ω) item p.1 p.2} ≤ ENNReal.ofReal (δ / 2)) ∧
    -- (c) cost: one iteration, the trials, and the qubits of the oracle
    (D.oracle.length + (reflect D.b hb3).length ≤ Gf D sdec + 6 * D.b) ∧
    ((K : ℝ) * ((B : ℝ) + 1) * ((Gf D sdec + 6 * D.b : ℕ) : ℝ) ≤
      42 * K * ((Gf D sdec + 6 * D.b : ℕ) : ℝ) / Real.sqrt P) ∧
    (∀ g ∈ D.oracle, ∀ j, g.touches j →
      j < D.b + D.ρ + D.r + 1 + max (max sdec D.st) (max (2 * D.r) D.b)) ∧
    -- (d) polynomial form
    (Gf D sdec + 6 * D.b ≤
      2 ^ D.L * (8 * D.st + 2 * D.r + 8 * sdec + 2 * D.ρ + 8 * D.r + 1 + 6 * D.b)) := by
  intro mk K B
  refine ⟨?_, ?_, iteration_gates D sdec hd hT hb3, ?_, ?_, ?_⟩
  · intro hns x w
    exact not_accept_of_no_marked K B mk _ item (fun y => by
      obtain ⟨s1, s2⟩ := y
      simp only [mk]
      rw [hrun]
      exact H1 hns _ _) x w
  · intro hs
    obtain ⟨Adm, hAdm, hf⟩ := H2 hs
    have hmf := marked_fraction hM hMK f P hP.le Adm hAdm hf
    have hcm := card_marked (b1 := b1) (q := q) hM e f mk (fun s1 s2 => by simp only [mk]; exact hrun s1 s2)
    have hN := card_space b1 q e
    have hPt : P * (Fintype.card (Sp b1 q) : ℝ) ≤ 4 * ({x : Sp b1 q | mk x = true}.ncard : ℝ) := by
      rw [hN, hcm]
      exact_mod_cast hmf
    have := reject_prob_le (X := Sp b1 q) (μ := μ) (R := R) (G := G) K mk item
      (fun ω => by simpa [mk] using hitem hs ω) _ rfl P hP hP1 hPt hproc
    refine this.trans ?_
    rw [show (1 / 2 : ℝ≥0∞) ^ K = ENNReal.ofReal (((1 : ℝ) / 2) ^ K) by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
    exact ENNReal.ofReal_le_ofReal (half_pow_le δ hδ)
  · exact total_cost_le K P hP hP1 _ (Nat.cast_nonneg _)
  · exact oracle_wires D _ (hd.trans (by omega)) (fun m => (hT m).trans (by omega)) (by omega)
  · have h2 : 2 ^ (D.L + 1) = 2 * 2 ^ D.L := by ring
    have h1 : 1 ≤ 2 ^ D.L := Nat.one_le_two_pow
    unfold Gf
    rw [h2]
    nlinarith


theorem fval_congr (D : RunData) (S S' : ℕ → Bool) (h : ∀ j, j < D.b → S j = S' j) :
    D.fval S = D.fval S' := by
  have hd : D.decv S = D.decv S' := by
    funext j
    unfold RunData.decv
    rw [BCircuit.eval_congr D.Dec S S' (fun j hj => h j (by rw [D.hDu] at hj; exact hj))]
  unfold RunData.fval RunData.termbit
  rw [hd]

/-- The oracle writes the value of the run onto the answer qubit. -/
theorem oracle_computes (D : RunData) (sdec : ℕ) (hd : D.Dec.size ≤ sdec)
    (hT : ∀ m, (D.T m).size ≤ D.st) (b1 q : ℕ) (hb : D.b = b1 + q)
    (s1 : Fin b1 → Bool) (s2 : Fin q → Bool) (S0 : ℕ → Bool)
    (hin : ∀ j, j < D.b → S0 j = embed b1 q s1 s2 j)
    (hz : ∀ i, i < max (max sdec D.st) (2 * D.r) → S0 (D.pool0 + i) = false)
    (hA : ∀ j, j < D.ρ → S0 (D.b + j) = false) (hacc : ∀ j, j < D.r → S0 (D.b + D.ρ + j) = false) :
    applyList D.oracle S0 =
      xorT (fun i => i = D.b + D.ρ + D.r) (fun _ => D.fval (embed b1 q s1 s2)) S0 := by
  have := D.oracle_correct (max (max sdec D.st) (2 * D.r))
    (hd.trans (by omega)) (fun m => (hT m).trans (by omega)) (by omega) S0 hz hA hacc
  rw [this]
  congr 1
  funext _
  exact fval_congr D S0 _ (fun j hj => hin j hj)

/-- With no marked item the algorithm rejects with probability one. -/
theorem reject_one_of_no_marked {K : ℕ} {Ω X : Type*} [MeasurableSpace Ω] [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X]
    (ν : Measure ((Fin K → X) × (Fin K → Ω))) [IsProbabilityMeasure ν] (B : ℕ) (mk : X → Bool)
    (U : Ω → ℕ) (item : Ω → X) (h : ∀ y, mk y = false) :
    ν {p | ¬ Accept K B mk U item p.1 p.2} = 1 := by
  have : {p : (Fin K → X) × (Fin K → Ω) | ¬ Accept K B mk U item p.1 p.2} = Set.univ := by
    ext p; simp [not_accept_of_no_marked K B mk U item h p.1 p.2]
  rw [this]; exact measure_univ

end U01C11
