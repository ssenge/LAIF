import U01C11_NonZero

/-!
# The reversible oracle for one run

Registers: `s` (wires `0 .. b-1`), `A` (`b .. b+ρ-1`), `acc` (`b+ρ .. b+ρ+r-1`), `y` (wire
`b+ρ+r`) and an ancilla pool starting at `b+ρ+r+1`. The oracle decodes `s` into `A`, adds the
`2^L` term values into `acc` one after the other, writes `[acc ≠ 0]` into `y`, and undoes the
additions and the decoding. The number of gates is
`2^{L+1}(4 s_t + r) + 8 s_dec + 2ρ + 8r + 1` at most.
-/

namespace U01C11

theorem RGate.touches_map (σ : ℕ → ℕ) (g : RGate) (i : ℕ) (h : (g.map σ).touches i) :
    ∃ j, g.touches j ∧ σ j = i := by
  cases g with
  | x t => exact ⟨t, rfl, h.symm⟩
  | cnot c t =>
    rcases h with h | h
    · exact ⟨c, Or.inl rfl, h.symm⟩
    · exact ⟨t, Or.inr rfl, h.symm⟩
  | ccnot c₁ c₂ t =>
    rcases h with h | h | h
    · exact ⟨c₁, Or.inl rfl, h.symm⟩
    · exact ⟨c₂, Or.inr (Or.inl rfl), h.symm⟩
    · exact ⟨t, Or.inr (Or.inr rfl), h.symm⟩

theorem RGate.ok_map (σ : ℕ → ℕ) (hσ : Function.Injective σ) (g : RGate) (h : g.Ok) :
    (g.map σ).Ok := by
  cases g with
  | x t => trivial
  | cnot c t => exact fun e => h (hσ e)
  | ccnot c₁ c₂ t => exact ⟨fun e => h.1 (hσ e), fun e => h.2 (hσ e)⟩

theorem allOk_map (σ : ℕ → ℕ) (hσ : Function.Injective σ) (gs : List RGate) (h : AllOk gs) :
    AllOk (gs.map (RGate.map σ)) := by
  intro g hg
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
  exact RGate.ok_map σ hσ g' (h g' hg')

/-- Exclusive-or of `c 0, ..., c (n-1)`. -/
def xsum : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | n + 1, c => Bool.xor (xsum n c) (c n)

theorem xorT_xorT (T : ℕ → Prop) [DecidablePred T] (c c' : ℕ → Bool) (s : ℕ → Bool) :
    xorT T c (xorT T c' s) = xorT T (fun i => Bool.xor (c' i) (c i)) s := by
  funext i; unfold xorT; split_ifs
  · exact Bool.xor_assoc _ _ _
  · rfl

theorem xorT_congr (T : ℕ → Prop) [DecidablePred T] (c c' : ℕ → Bool) (s : ℕ → Bool)
    (h : ∀ i, T i → c i = c' i) : xorT T c s = xorT T c' s := by
  funext i; unfold xorT; split_ifs with hi
  · rw [h i hi]
  · rfl

theorem xorT_pred (T T' : ℕ → Prop) [DecidablePred T] [DecidablePred T'] (h : ∀ i, T i ↔ T' i)
    (c s : ℕ → Bool) : xorT T c s = xorT T' c s := by
  funext i; unfold xorT
  by_cases hi : T i
  · rw [if_pos hi, if_pos ((h i).1 hi)]
  · rw [if_neg hi, if_neg (mt (h i).2 hi)]

/-- Data of one run: a decoder circuit and a family of term circuits. -/
structure RunData where
  b : ℕ
  ρ : ℕ
  r : ℕ
  hr : 1 ≤ r
  L : ℕ
  Dec : BCircuit
  hDu : Dec.u = b
  hDw : Dec.width = ρ
  T : ℕ → BCircuit
  hTu : ∀ i, (T i).u = ρ
  hTw : ∀ i, (T i).width = r
  st : ℕ

namespace RunData
variable (D : RunData)

/-- First wire of the ancilla pool. -/
def pool0 : ℕ := D.b + D.ρ + D.r + 1

/-- Gates of the decoding step. -/
def decG : List RGate := D.Dec.rev.map (RGate.map (placeσ 0 (D.b + D.ρ) D.pool0))

/-- Gates adding term `i`. -/
def termG (i : ℕ) : List RGate :=
  (D.T i).rev.map (RGate.map (placeσ D.b (D.ρ + D.r) D.pool0))

/-- Gates adding the terms `0, ..., n-1`. -/
def sumG (n : ℕ) : List RGate := (List.range n).flatMap D.termG

/-- Gates writing `[acc ≠ 0]` into `y`. -/
def zG : List RGate :=
  (nzCirc D.r D.hr).rev.map (RGate.map (placeσ (D.b + D.ρ) (D.r + 1) D.pool0))

/-- The decode-and-sum part. -/
def pre : List RGate := D.decG ++ D.sumG (2 ^ D.L)

/-- The oracle. -/
def oracle : List RGate := D.pre ++ D.zG ++ D.pre.reverse


/-- Decoded register values on the input `S`. -/
def decv (S : ℕ → Bool) : ℕ → Bool := fun j => (D.Dec.eval S).getD j false

/-- Bit `j` of term `m` on the input `S`. -/
def termbit (S : ℕ → Bool) (m j : ℕ) : Bool := ((D.T m).eval (D.decv S)).getD j false

/-- The value of the run: `1` iff the bitwise exclusive-or of all terms is non-zero. -/
def fval (S : ℕ → Bool) : Bool :=
  decide (∃ j, j < D.r ∧ xsum (2 ^ D.L) (fun m => D.termbit S m j) = true)

theorem xorT_false (T : ℕ → Prop) [DecidablePred T] (s : ℕ → Bool) :
    xorT T (fun _ => false) s = s := by
  funext i; unfold xorT; split_ifs <;> simp

theorem step_dec (S0 : ℕ → Bool) (hz : ∀ i, i < D.Dec.size → S0 (D.pool0 + i) = false) :
    applyList D.decG S0 =
      xorT (fun i => D.b ≤ i ∧ i < D.b + D.ρ) (fun i => D.decv S0 (i - D.b)) S0 := by
  have := D.Dec.rev_placed' D.b D.ρ 0 D.pool0 D.hDu D.hDw S0 (by unfold pool0; omega) hz
  simp only [Nat.zero_add] at this
  unfold decG
  rw [this]
  exact xorT_pred _ _ (fun i => by simp) _ _

theorem step_term (m : ℕ) (S : ℕ → Bool) (hz : ∀ i, i < (D.T m).size → S (D.pool0 + i) = false) :
    applyList (D.termG m) S =
      xorT (fun i => D.b + D.ρ ≤ i ∧ i < D.b + D.ρ + D.r)
        (fun i => ((D.T m).eval (fun j => S (D.b + j))).getD (i - (D.b + D.ρ)) false) S :=
  (D.T m).rev_placed' D.ρ D.r D.b D.pool0 (D.hTu m) (D.hTw m) S (by unfold pool0; omega) hz

theorem step_sum (x : ℕ → Bool) (S1 : ℕ → Bool)
    (hz : ∀ m i, i < (D.T m).size → S1 (D.pool0 + i) = false)
    (hA : ∀ j, j < D.ρ → S1 (D.b + j) = x j) (n : ℕ) :
    applyList (D.sumG n) S1 =
      xorT (fun i => D.b + D.ρ ≤ i ∧ i < D.b + D.ρ + D.r)
        (fun i => xsum n (fun m => ((D.T m).eval x).getD (i - (D.b + D.ρ)) false)) S1 := by
  induction n with
  | zero => simp [sumG, applyList, xsum, xorT_false]
  | succ n ih =>
    have hs : D.sumG (n + 1) = D.sumG n ++ D.termG n := by
      simp [sumG, List.range_succ, List.flatMap_append]
    rw [hs, applyList_append, ih, step_term D n _ (fun i hi => by
      simp only [xorT]
      rw [if_neg (by unfold pool0; omega)]; exact hz n i hi)]
    rw [xorT_xorT]
    apply xorT_congr
    intro i _
    have hev : (D.T n).eval (fun j => xorT (fun i => D.b + D.ρ ≤ i ∧ i < D.b + D.ρ + D.r)
        (fun i => xsum n (fun m => ((D.T m).eval x).getD (i - (D.b + D.ρ)) false)) S1 (D.b + j))
        = (D.T n).eval x := by
      apply BCircuit.eval_congr
      intro j hj
      rw [D.hTu] at hj
      simp only [xorT]
      rw [if_neg (by omega)]; exact hA j hj
    rw [hev]
    simp [xsum]


theorem step_z (S : ℕ → Bool) (hz : ∀ i, i < 2 * D.r → S (D.pool0 + i) = false) :
    applyList D.zG S =
      xorT (fun i => i = D.b + D.ρ + D.r)
        (fun _ => decide (∃ j, j < D.r ∧ S (D.b + D.ρ + j) = true)) S := by
  have := (nzCirc D.r D.hr).rev_placed' D.r 1 (D.b + D.ρ) D.pool0 rfl rfl S
    (by unfold pool0; omega) (fun i hi => hz i (by rw [nzCirc_size] at hi; exact hi))
  unfold zG
  rw [this]
  rw [xorT_pred _ (fun i => i = D.b + D.ρ + D.r) (fun i => by omega)]
  apply xorT_congr
  intro i hi
  subst hi
  simp [nzCirc_eval]


theorem placeσ_ne (base m pool y : ℕ) (h1 : base + m ≤ y) (h2 : y < pool) (j : ℕ) :
    placeσ base m pool j ≠ y := by
  unfold placeσ; split_ifs <;> omega

theorem pre_ok : AllOk D.pre := by
  intro g hg
  simp only [pre, List.mem_append, sumG, List.mem_flatMap] at hg
  rcases hg with hg | ⟨m, _, hg⟩
  · unfold decG at hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    exact RGate.ok_map _ (placeσ_inj _ _ _ (by unfold pool0; omega)) g' (D.Dec.rev_ok g' hg')
  · unfold termG at hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    exact RGate.ok_map _ (placeσ_inj _ _ _ (by unfold pool0; omega)) g' ((D.T m).rev_ok g' hg')

theorem pre_avoid : ∀ g ∈ D.pre.reverse, ∀ j, g.touches j →
    ¬ (fun i => i = D.b + D.ρ + D.r) j := by
  intro g hg j hj hjy
  simp only [List.mem_reverse, pre, List.mem_append, sumG, List.mem_flatMap] at hg
  rcases hg with hg | ⟨m, _, hg⟩
  · unfold decG at hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    obtain ⟨j', _, hj'⟩ := RGate.touches_map _ g' j hj
    exact placeσ_ne 0 (D.b + D.ρ) D.pool0 (D.b + D.ρ + D.r) (by omega) (by unfold pool0; omega) j'
      (hj'.trans hjy)
  · unfold termG at hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    obtain ⟨j', _, hj'⟩ := RGate.touches_map _ g' j hj
    exact placeσ_ne D.b (D.ρ + D.r) D.pool0 (D.b + D.ρ + D.r) (by omega) (by unfold pool0; omega) j'
      (hj'.trans hjy)

/-- Correctness of the oracle on a register with zero accumulator, zero decoded register and zero
ancillas: it xors the value of the run onto `y`. -/
theorem oracle_correct (pm : ℕ) (hd : D.Dec.size ≤ pm) (ht : ∀ m, (D.T m).size ≤ pm)
    (hzr : 2 * D.r ≤ pm) (S0 : ℕ → Bool) (hz : ∀ i, i < pm → S0 (D.pool0 + i) = false)
    (hA : ∀ j, j < D.ρ → S0 (D.b + j) = false) (hacc : ∀ j, j < D.r → S0 (D.b + D.ρ + j) = false) :
    applyList D.oracle S0 = xorT (fun i => i = D.b + D.ρ + D.r) (fun _ => D.fval S0) S0 := by
  set x := D.decv S0 with hx
  have h1 := D.step_dec S0 (fun i hi => hz i (by omega))
  set S1 := applyList D.decG S0 with hS1
  have hz1 : ∀ m i, i < (D.T m).size → S1 (D.pool0 + i) = false := by
    intro m i hi
    rw [h1]; simp only [xorT]
    rw [if_neg (by unfold pool0; omega)]; exact hz i (by have := ht m; omega)
  have hA1 : ∀ j, j < D.ρ → S1 (D.b + j) = x j := by
    intro j hj
    rw [h1]; simp only [xorT]
    rw [if_pos (by omega), hA j hj, Nat.add_sub_cancel_left]; (simp only [Bool.false_xor]) <;> rfl
  have h2 := D.step_sum x S1 hz1 hA1 (2 ^ D.L)
  set S2 := applyList (D.sumG (2 ^ D.L)) S1 with hS2
  have hpre : applyList D.pre S0 = S2 := by
    unfold pre; rw [applyList_append]
  have hz2 : ∀ i, i < 2 * D.r → S2 (D.pool0 + i) = false := by
    intro i hi
    rw [h2, h1]; simp only [xorT]
    rw [if_neg (by unfold pool0; omega), if_neg (by unfold pool0; omega)]
    exact hz i (by omega)
  have h3 := D.step_z S2 hz2
  have hacc2 : ∀ j, j < D.r → S2 (D.b + D.ρ + j) = xsum (2 ^ D.L) (fun m => D.termbit S0 m j) := by
    intro j hj
    rw [h2, h1]; simp only [xorT]
    rw [if_pos (by omega), if_neg (by omega), hacc j hj, Nat.add_sub_cancel_left]
    simp [termbit, hx]
  have hz3 : decide (∃ j, j < D.r ∧ S2 (D.b + D.ρ + j) = true) = D.fval S0 := by
    unfold fval
    congr 1
    apply propext
    constructor <;> rintro ⟨j, hj, h⟩ <;> exact ⟨j, hj, by rwa [hacc2 j hj] at *⟩
  simp only [oracle, applyList_append]
  rw [hpre, h3, applyList_xorT _ _ _ D.pre_avoid, hz3, ← hpre, applyList_reverse_apply _ D.pre_ok]


theorem sumG_length (hT : ∀ m, (D.T m).size ≤ D.st) (n : ℕ) :
    (D.sumG n).length ≤ n * (4 * D.st + D.r) := by
  induction n with
  | zero => simp [sumG]
  | succ n ih =>
    have hs : D.sumG (n + 1) = D.sumG n ++ D.termG n := by
      simp [sumG, List.range_succ, List.flatMap_append]
    have h1 : (D.termG n).length ≤ 4 * D.st + D.r := by
      have := (D.T n).rev_length
      have h2 := hT n
      have h3 := D.hTw n
      unfold termG; simp only [List.length_map]
      omega
    rw [hs, List.length_append]
    nlinarith

/-- Gate count of the oracle: at most `2^{L+1}(4 s_t + r) + 8 s_dec + 2ρ + 8r + 1`. -/
theorem oracle_length (sdec : ℕ) (hd : D.Dec.size ≤ sdec) (hT : ∀ m, (D.T m).size ≤ D.st) :
    D.oracle.length ≤ 2 ^ (D.L + 1) * (4 * D.st + D.r) + 8 * sdec + 2 * D.ρ + 8 * D.r + 1 := by
  have h1 : D.decG.length ≤ 4 * sdec + D.ρ := by
    have := D.Dec.rev_length
    have h3 := D.hDw
    unfold decG; simp only [List.length_map]
    omega
  have h2 := D.sumG_length hT (2 ^ D.L)
  have h3 : D.zG.length ≤ 8 * D.r + 1 := by
    have := (nzCirc D.r D.hr).rev_length
    rw [nzCirc_size, nzCirc_width] at this
    unfold zG; simp only [List.length_map]
    omega
  unfold oracle pre
  simp only [List.length_append, List.length_reverse]
  rw [pow_succ]
  nlinarith

end RunData
end U01C11
