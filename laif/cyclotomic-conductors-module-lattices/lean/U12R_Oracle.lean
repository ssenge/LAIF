import U12R_Rank

/-!
# Reading a canonical filtration

Lean: cost model with named primitive costs. A query costs the filtration
charge of the ledger. Reading its length and returning a term or the
semistability certificate costs the final charge.
-/
noncomputable section
namespace U12R
open U12W
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {c k : ℕ}

def readChain (Q : Level H) : Option (Submodule ℤ H) :=
  if 1 < Q.s then some (Q.T.F 1) else none

def program (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (readCost : ℕ) :
    CycG.Prog Unit (Level H) (Option (Submodule ℤ H)) :=
  .query () fun q => .tick readCost (.ret (readChain q))

def run (Q : Level H) (L : Ledger) :=
  (program H L.finish).trace (fun _ => (Q, (L.call 0).filterCost))

def Cost (Q : Level H) (L : Ledger) : Prop :=
  (run Q L).qs = [()] ∧ (run Q L).own = L.finish ∧
  (run Q L).osteps = (L.call 0).filterCost ∧
  (run Q L).out.2 = (L.call 0).filterCost + L.finish

theorem cost (Q : Level H) (L : Ledger) : Cost Q L := by
  simp [Cost, run, program, CycG.Prog.trace, CycG.Trace.out, Nat.add_comm]

variable (X : Input H) (Q : Level H)

/-- The interior terms are precisely the dense saturated lines. The empty
answer certifies the determinant inequality for every nonzero saturated submodule. -/
structure Correct (c : ℕ) (L : Ledger) : Prop where
  length : 1 ≤ Q.s ∧ Q.s ≤ 2
  ends : Q.T.F 0 = ⊥ ∧ Q.T.F Q.s = X.M
  term : ∀ A, Interior Q A ↔ Dense X Q c A
  proper : ∀ A, Interior Q A → ⊥ < A ∧ A < X.M
  result : ∀ A, (run Q L).res = some A ↔ Dense X Q c A
  unique : ∀ A B, Dense X Q c A → Dense X Q c B → A = B
  certificate : (run Q L).res = none ↔ Semistable X Q
  unstable : (∃ A, Interior Q A) ↔ ¬ Semistable X Q
  time : Cost Q L

variable [FiniteDimensional ℝ H]

theorem term_iff (hc : 3 ≤ c) (p : Profile X Q c) (a : Chain X Q c)
    (b : LineBound X Q c) (A : Submodule ℤ H) :
    Interior Q A ↔ Dense X Q c A := by
  rcases shape X Q hc a with hs | ⟨hs, hr⟩
  · constructor
    · rintro ⟨i, hi, hj, _⟩
      omega
    · rintro ⟨hl, hd⟩
      have ht : Q.T.F 1 = X.M := (congrArg Q.T.F hs.symm).trans p.1
      have hm := p.2.2.2.2.2.2 A hl.1 (line_ne X Q hc hl)
      rw [← first_nd X Q hc p a, ht] at hm
      exact (hd.not_ge hm).elim
  · obtain ⟨hlo, hhi⟩ := gap X Q hc p a hs hr
    have hl : Line X Q c (Q.T.F 1) :=
      ⟨a.sat 1 (by omega), (p.2.1 1 (by omega)).symm.trans hr⟩
    constructor
    · rintro ⟨i, hi, hj, rfl⟩
      have he : i = 1 := by omega
      rw [he]
      exact ⟨hl, (first_nd X Q hc p a).trans_lt hlo⟩
    · rintro ⟨ha, hd⟩
      have hle : A ≤ Q.T.F 1 := by
        by_contra hn
        exact (hd.trans hhi).not_ge (b 1 (by omega) A ha hn)
      exact ⟨1, one_pos, by omega, (line_eq X Q ha hl hle).symm⟩

theorem read_iff (L : Ledger) (hs : Q.s ≤ 2) (A : Submodule ℤ H) :
    (run Q L).res = some A ↔ Interior Q A := by
  change readChain Q = some A ↔ _
  unfold readChain
  split
  next h =>
    rw [Option.some.injEq]
    constructor
    · exact fun he => ⟨1, one_pos, h, he⟩
    · rintro ⟨i, hi, hj, he⟩
      rwa [show i = 1 by omega] at he
  next h =>
    constructor
    · intro he; cases he
    · rintro ⟨i, hi, hj, _⟩
      omega

/-- Theorem 11(b). For every conductor at least three, one canonical
filtration query suffices to find the unique dense saturated line or
certify semistability. -/
theorem theorem11b (R : Run E H c k) (L : Ledger) (hc : 3 ≤ c)
    (hx : RankTwo X (R.Q R.t) c) (h : N1 R) (u : N2 R) (e : E1 R) (b : E23 R)
    (p : Profile X (R.Q R.t) c) (v : LineBound X (R.Q R.t) c) :
    Correct X (R.Q R.t) c L := by
  let q := R.Q R.t
  have a := chain_of_run X R hx p h u e b
  have hs : q.s = 1 ∨ (q.s = 2 ∧ q.rank 1 = c.totient) := shape X q hc a
  have lim : 1 ≤ q.s ∧ q.s ≤ 2 := by omega
  have ht := term_iff X q hc p a v
  have res : ∀ A, (run q L).res = some A ↔ Dense X q c A :=
    fun A => (read_iff q L lim.2 A).trans (ht A)
  have hn : (run q L).res = none ↔ Semistable X q := by
    constructor
    · intro hnone A ha hne
      have h1 : q.s = 1 := by
        change readChain q = none at hnone
        unfold readChain at hnone
        split at hnone
        · cases hnone
        · omega
      have hend : q.T.F 1 = X.M := (congrArg q.T.F h1.symm).trans p.1
      have hh : q.T.ν 1 ≤ X.nd A := p.2.2.2.2.2.2 A ha hne
      rwa [← first_nd X q hc p a, hend] at hh
    · intro hsem
      cases he : (run q L).res with
      | none => rfl
      | some A =>
        have hd := (res A).mp he
        exact (hd.2.not_ge (hsem A hd.1.1 (line_ne X q hc hd.1))).elim
  refine ⟨lim, ⟨a.good.zero, p.1⟩, ht, ?_, res, ?_, hn, ?_, cost q L⟩
  · intro A hA
    have hd := (ht A).mp hA
    refine ⟨bot_lt_iff_ne_bot.mpr (line_ne X q hc hd.1), lt_of_le_of_ne hd.1.1.1 ?_⟩
    intro he
    exact hd.2.ne (congrArg X.nd he)
  · intro A B hA hB
    exact Option.some.inj (((res A).mpr hA).symm.trans ((res B).mpr hB))
  · constructor
    · rintro ⟨A, hA⟩ hsem
      have he := (read_iff q L lim.2 A).mpr hA
      rw [hn.mpr hsem] at he
      cases he
    · intro hns
      cases he : (run q L).res with
      | none => exact (hns (hn.mp he)).elim
      | some A => exact ⟨A, (read_iff q L lim.2 A).mp he⟩

end U12R
