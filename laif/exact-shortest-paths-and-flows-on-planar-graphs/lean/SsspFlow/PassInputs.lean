import SsspFlow.PassDefs

/-!
# Local inputs of the two passes

A directed pair of neighbours has no arc, a zero arc, or an arc from the corner
of a dart to its first intermediate node. Both endpoints of the last arc know
the cost and sign of the same dart. These data and the common cap determine
both the scaled lengths and the lengths for the exact pass.
-/

set_option autoImplicit false
open scoped ENNReal
namespace SsspFlow.Congest

open XNode Kind FourColor FlowScaling
open Cslib.Congest Cslib.Congest.Algorithm

namespace Net

variable {V : Type} [Fintype V] [DecidableEq V] {N : Net V}

/-! ### Lemma 3: the local data give the inputs -/

/-- Unit costs distinguish the three possible types of a directed pair of neighbours. -/
private theorem pass_arc_cases {n : ℕ} {e : V × V × Kind ≃ Fin n} {a b : Fin n}
    (hab : (dualNet N e).G.Adj a b) :
    (∀ g, dualW e g a b = none) ∨ (∀ g, dualW e g a b = some 0) ∨
      ∃ x : N.G.Dart, a = idx N e corner x ∧ b = idx N e m1 x := by
  cases hw : dualW e (fun _ _ => 1) a b with
  | none =>
    left
    intro g
    have hk : ∀ (k l : Kind) (z : ℤ), kindW 1 k l = none → kindW z k l = none := by
      intro k l z
      cases k <;> cases l <;> simp [kindW]
    unfold dualW at hw ⊢
    split
    · rfl
    · rename_i h
      rw [if_neg h] at hw
      exact hk _ _ _ hw
  | some z =>
    cases dual_arc hab hw with
    | cost x => exact Or.inr (Or.inr ⟨x, rfl, rfl⟩)
    | _ =>
      right
      left
      intro g
      simp only [dualW_idx, kindW]

/-- The arc from a corner to its first intermediate node has the given natural cost. -/
private theorem pass_cost_len {n : ℕ} (e : V × V × Kind ≃ Fin n) (g : V → V → ℕ)
    (M : ℕ) (x : N.G.Dart) :
    capLen (dualLen e g) M (idx N e corner x) (idx N e m1 x) = g x.fst x.snd := by
  simp [capLen, dualLen, dualW_idx, kindW]

private theorem pass_natG_dart (C : N.G.Dart → ℤ) (x : N.G.Dart) :
    natG C x.fst x.snd = (C x).toNat := by
  unfold natG
  rw [dif_pos x.adj]

private theorem RPath.dloc_sig_idx (R : N.RPath) {n : ℕ} (e : V × V × Kind ≃ Fin n)
    (Q : SPath (dualNet N e)) (x₀ y₀ : (dualNet N e).G.Dart × Bool) (cap : N.G.Dart → ℤ)
    (k : Kind) (x : N.G.Dart) :
    (R.dloc e Q x₀ y₀ cap (idx N e k x)).sig = R.sig x := by
  simp only [RPath.dloc, idx, Equiv.symm_apply_apply, dif_pos x.adj] <;> rfl

/-- The two endpoints recover the same capped length for the directed pair. -/
private theorem RPath.pass_lengths (R : N.RPath) {n : ℕ} (e : V × V × Kind ≃ Fin n)
    (Q : SPath (dualNet N e)) (x₀ y₀ : (dualNet N e).G.Dart × Bool) (cap C : N.G.Dart → ℤ)
    (c : Fin n → ℕ)
    (hc : ∀ x, c (idx N e corner x) = (C x).toNat ∧ c (idx N e m1 x) = (C x).toNat)
    {a b : Fin n} (hab : (dualNet N e).G.Adj a b) :
    let M := 1 + ∑ x : N.G.Dart, (C x).toNat
    let l := R.dloc e Q x₀ y₀ cap
    let d := capLen (dualLen e (R.heavy (natG C))) (N.capM (natG C)) a b
    d = locLen M (c a) (decide ((l a).sig ≠ 0)) ((l a).arcOut b) ∧
    d = locLen M (c b) (decide ((l b).sig ≠ 0)) ((l b).arcIn a) := by
  have hM : N.capM (natG C) = 1 + ∑ x : N.G.Dart, (C x).toNat := by
    unfold capM
    simp only [pass_natG_dart]
  have hout : (R.dloc e Q x₀ y₀ cap a).arcOut b =
      (dualW e (fun _ _ => 1) a b).map (fun z => decide (z = 1)) := rfl
  have hin : (R.dloc e Q x₀ y₀ cap b).arcIn a =
      (dualW e (fun _ _ => 1) a b).map (fun z => decide (z = 1)) := rfl
  simp only [hout, hin]
  rcases pass_arc_cases hab with hw | hw | ⟨x, rfl, rfl⟩
  · simp [capLen, dualLen, hw, hM, locLen]
  · simp [capLen, dualLen, hw, locLen]
  · simp only [pass_cost_len, RPath.dloc_sig_idx, (hc x).1, (hc x).2]
    by_cases h : R.sig x = 0
    · simp [dualW_idx, kindW, locLen, h, R.heavy_of_sig_zero (natG C) h, pass_natG_dart]
    · simp [dualW_idx, kindW, locLen, h, R.heavy_of_sig_ne (natG C) h, hM]

/-- The lengths of both runs are computed from local data. -/
theorem RPath.inputs_local (R : N.RPath) {n : ℕ} (e : V × V × Kind ≃ Fin n) (Q : SPath (dualNet N e))
    (x₀ y₀ : (dualNet N e).G.Dart × Bool) (cap C : N.G.Dart → ℤ) (hC : ∀ d, 0 ≤ C d) (c : Fin n → ℕ)
    (hc : ∀ x, c (idx N e corner x) = (C x).toNat ∧ c (idx N e m1 x) = (C x).toNat) :
    (∀ a, flagIn (dualNet N e) (R.scaled (natG C) e) Q.r Q.sp (some (x₀, y₀)) a =
        (R.dloc e Q x₀ y₀ cap a).flag (1 + ∑ x : N.G.Dart, (C x).toNat) (c a)) ∧
    ∀ (φ : Fin n → ℕ∞) (a : Fin n),
      (dualNet N e).oracleIn (R.exactLen e C) φ a =
        (R.dloc e Q x₀ y₀ cap a).oracle (1 + 9 * ∑ x : N.G.Dart, (C x).toNat) (9 * c a) (φ a) := by
  have hn : ∀ a, (R.dloc e Q x₀ y₀ cap a).nbrs = (dualNet N e).rotList a := fun _ => rfl
  constructor
  · intro a
    refine Prod.ext ?_ rfl
    simp only [flagIn, localIn, DualLoc.flag, hn, (dualNet N e).mem_rotList, LocalIn.mk.injEq, true_and]
    constructor
    · funext u
      by_cases hu : (dualNet N e).G.Adj a u
      · simp only [if_pos hu, RPath.scaled, (R.pass_lengths e Q x₀ y₀ cap C c hc hu).1]
      · simp only [if_neg hu]
    · funext u
      by_cases hu : (dualNet N e).G.Adj a u
      · simp only [if_pos hu, RPath.scaled, (R.pass_lengths e Q x₀ y₀ cap C c hc hu.symm).2]
      · simp only [if_neg hu]
  · intro φ a
    have h9 : ∀ x, (9 * C x).toNat = 9 * (C x).toNat := by
      intro x
      have := hC x
      omega
    have hc9 : ∀ x, 9 * c (idx N e corner x) = (9 * C x).toNat ∧
        9 * c (idx N e m1 x) = (9 * C x).toNat := by
      intro x
      rw [(hc x).1, (hc x).2, h9]
      exact ⟨rfl, rfl⟩
    have hsum : (∑ x : N.G.Dart, (9 * C x).toNat) = 9 * ∑ x : N.G.Dart, (C x).toNat := by
      simp only [h9, Finset.mul_sum]
    rw [← hsum]
    simp only [oracleIn, DualLoc.oracle, hn, (dualNet N e).mem_rotList, OracleIn.mk.injEq, true_and, and_true]
    constructor
    · funext u
      by_cases hu : (dualNet N e).G.Adj a u
      · simp only [if_pos hu, RPath.exactLen,
          (R.pass_lengths e Q x₀ y₀ cap (fun x => 9 * C x) (fun v => 9 * c v) hc9 hu).1]
      · simp only [if_neg hu]
    · funext u
      by_cases hu : (dualNet N e).G.Adj a u
      · simp only [if_pos hu, RPath.exactLen,
          (R.pass_lengths e Q x₀ y₀ cap (fun x => 9 * C x) (fun v => 9 * c v) hc9 hu.symm).2]
      · simp only [if_neg hu]

/-- On the triangle the constant local cost satisfies both endpoint equations.
The outgoing length at the corner of the dart `0 → 2` distinguishes capacities
`3` and `0`. -/
theorem RPath.inputs_local_nonvacuous :
    ∃ (e : Fin 3 × Fin 3 × Kind ≃ Fin 45) (Q : SPath (dualNet triNet e))
      (x₀ y₀ : (dualNet triNet e).G.Dart × Bool) (c : Fin 45 → ℕ),
      (∀ _d : triNet.G.Dart, (0 : ℤ) ≤ 3) ∧
      (∀ x : triNet.G.Dart, c (idx triNet e corner x) = (3 : ℤ).toNat ∧
        c (idx triNet e m1 x) = (3 : ℤ).toNat) ∧
      ∃ a, flagIn (dualNet triNet e) (triPath.scaled (natG (N := triNet) fun _ => 3) e)
          Q.r Q.sp (some (x₀, y₀)) a ≠
        flagIn (dualNet triNet e) (triPath.scaled (natG (N := triNet) fun _ => 0) e)
          Q.r Q.sp (some (x₀, y₀)) a := by
  let e : Fin 3 × Fin 3 × Kind ≃ Fin 45 := Fintype.equivFinOfCardEq (by simp [Kind.card_eq])
  obtain ⟨Q, -⟩ := triPath.exists_spath triPath_zig.1 e
  have ha : (dualNet triNet e).G.Adj (idx triNet e corner tri02) (idx triNet e m1 tri02) :=
    adj_idx (by simp [Net.xList])
  let d : (dualNet triNet e).G.Dart := ⟨(idx triNet e corner tri02, idx triNet e m1 tri02), ha⟩
  refine ⟨e, Q, (d, true), (d.symm, true), fun _ => 3, fun _ => by norm_num,
    fun _ => ⟨rfl, rfl⟩, idx triNet e corner tri02, ?_⟩
  have hlen : ∀ C : triNet.G.Dart → ℤ,
      triPath.scaled (natG C) e (idx triNet e corner tri02) (idx triNet e m1 tri02) =
        18 * 45 * (C tri02).toNat + 1 := by
    intro C
    simp only [RPath.scaled, pass_cost_len,
      triPath.heavy_of_sig_zero (natG C) tri02_sig.1, pass_natG_dart]
  intro heq
  have h := congrArg (fun i : FlagIn 45 => i.1.lenOut (idx triNet e m1 tri02)) heq
  simp only [flagIn, localIn, if_pos ha, hlen] at h <;> norm_num at h


end Net

end SsspFlow.Congest
