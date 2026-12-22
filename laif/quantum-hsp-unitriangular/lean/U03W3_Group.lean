import Mathlib
import UnitriHSPMain
import Targets.QModel
import Targets.Hyp
import U03T1_Group
import Units.T09_a_VerifyLogic

/-!
# Group theory and acceptance logic for the search stage

* `Fsub_one_one`: the subgroup `F_(1,1)` is the line `{c2 = b1}`; it is of split type.
* `twOr f' r`: the oracle `x ↦ f'(σ_(r⁻¹) x)`; it hides `hiddenAt T r` on `F_(1,1)` when `f'` hides `T`.
* acceptance of a generator list is sound (it forces the ratio `r` to be the marked direction) and complete
  (a generating list of `hiddenAt T r` is accepted when `r` is the marked direction).
* `Std h`: the standard form `b1 = z = c2 = 0` of the known generator; if it fails and the residual
  condition holds, the residual subgroup is the known cyclic group.
-/

namespace U03W3
open Targets UnitriHSP
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

theorem Fsub_one_one : Fsub ((1 : ZMod p), (1 : ZMod p)) = line (1 : ZMod p) := by
  ext g
  rw [mem_Fsub, mem_line]
  constructor
  · rintro ⟨t, ht⟩
    have h1 : g.b1 = t := by simpa using congrArg Prod.fst ht
    have h2 : g.c2 = t := by simpa using congrArg Prod.snd ht
    show g.c2 = 1 * g.b1
    rw [h1, h2, one_mul]
  · intro h
    refine ⟨g.b1, Prod.ext ?_ ?_⟩
    · simp
    · have : g.c2 = 1 * g.b1 := h
      simpa using this

theorem split4_Fsub : Split4 (Fsub ((1 : ZMod p), (1 : ZMod p))) := by
  rw [Fsub_one_one]; exact line_split 1

theorem hidesOn_congr {A B : Subgroup (U4 p)} {S : Type} (e : A = B) (g : U4 p → S)
    (H : Subgroup (U4 p)) (h : HidesOn A (fun x : A => g x) H) :
    HidesOn B (fun x : B => g x) H := by
  subst e; exact h

/-- The oracle seen by the solver at ratio `r`: `f'` composed with the inverse conjugation. -/
noncomputable def twOr {l : ℕ} (f' : U4 p → Bits l) (r : (ZMod p)ˣ) : U4 p → Bits l :=
  fun x => f' (cand r x)

theorem twOr_hidesOn {l : ℕ} {f' : U4 p → Bits l} {T : Subgroup (U4 p)} (hf : Hides f' T)
    (r : (ZMod p)ˣ) :
    HidesOn (Fsub ((1 : ZMod p), (1 : ZMod p))) (fun x : Fsub ((1 : ZMod p), (1 : ZMod p)) => twOr f' r x)
      (hiddenAt T r) :=
  hidesOn_congr Fsub_one_one.symm (twOr f' r) (hiddenAt T r) (restricted_hides hf r)

/-- The solver guarantee at ratio `r`. -/
theorem solver_guarantee {c l : ℕ} (hS : SolverCirc p c l (Fsub ((1 : ZMod p), (1 : ZMod p)))) :
    ∃ (n : ℕ) (C : Circ n (6 * wid p) l) (out : Fin (6 * (6 * wid p)) → Fin n),
      SmallCirc c p l C ∧ Function.Injective out ∧
      ∀ (f' : U4 p → Bits l) (T : Subgroup (U4 p)) (r : (ZMod p)ˣ), Hides f' T →
        9 / 10 ≤ probSub (bitOracle (twOr f' r)) C out (hiddenAt T r) := by
  obtain ⟨n, C, out, hsm, hinj, hg⟩ := hS
  exact ⟨n, C, out, hsm, hinj, fun f' T r hf => hg _ _ (twOr_hidesOn hf r)⟩

/-- The six candidate generators read off from an output string. -/
noncomputable def gensOf (p : ℕ) [Fact p.Prime] (w : Bits (6 * (6 * wid p))) : Fin 6 → U4 p :=
  fun i => decodeU p (fun q => getBit w ((i : ℕ) * (6 * wid p) + q))

theorem decodeGens_eq (w : Bits (6 * (6 * wid p))) :
    decodeGens p w = Subgroup.closure (Set.range (gensOf p w)) := rfl

/-- The standard form of the known generator. -/
def Std (h : U4 p) : Prop := h.b1 = 0 ∧ h.z = 0 ∧ h.c2 = 0

theorem std_of_zpowers_le {h h' : U4 p} (hh : Std h') (hmem : h ∈ Subgroup.zpowers h') : Std h := by
  obtain ⟨n, rfl⟩ := hmem
  show Std (h' ^ n)
  rw [zpow_known h' hh.1 hh.2.1 hh.2.2 n]
  exact ⟨rfl, rfl, rfl⟩

/-- If the known generator is not of standard form, the residual subgroup is the known cyclic group. -/
theorem eq_known_of_not_std {T : Subgroup (U4 p)} {h : U4 p} (hn : ¬ Std h)
    (hrem : Remaining T (Subgroup.zpowers h)) : T = Subgroup.zpowers h := by
  rcases hrem with h1 | ⟨g, _, _, hcase⟩
  · exact h1
  · exfalso
    apply hn
    rcases hcase with ⟨_, hK⟩ | ⟨h0, h0b, h0z, h0c, _, _, hK⟩
    · have : h ∈ Subgroup.zpowers h := Subgroup.mem_zpowers h
      rw [hK, Subgroup.mem_bot] at this
      subst this
      exact ⟨rfl, rfl, rfl⟩
    · have : h ∈ Subgroup.zpowers h := Subgroup.mem_zpowers h
      rw [hK] at this
      exact std_of_zpowers_le ⟨h0b, h0z, h0c⟩ this

/-- Case analysis of the residual condition for a standard known generator. -/
theorem residual_cases (hp : 5 ≤ p) {T : Subgroup (U4 p)} {h : U4 p}
    (hrem : Remaining T (Subgroup.zpowers h)) :
    T ≤ Subgroup.zpowers h ∨ ∃ r : (ZMod p)ˣ, Direction T (Subgroup.zpowers h) r := by
  rcases remaining_direction hp hrem with h1 | h1
  · exact Or.inl h1.le
  · exact Or.inr h1

/-- If `T ≤ K`, no ratio is marked. -/
theorem not_marked_of_le {T K : Subgroup (U4 p)} (hle : T ≤ K) (r : (ZMod p)ˣ) : ¬ Marked T K r := by
  rintro ⟨x, hx, hn⟩
  exact hn (hle hx.1)

/-- Soundness of acceptance: an accepted list marks the ratio. -/
theorem accept_marked {l : ℕ} {f' : U4 p → Bits l} {T : Subgroup (U4 p)} (hf : Hides f' T)
    {h : U4 p} (hs : Std h) (r : (ZMod p)ˣ) (gs : Fin 6 → U4 p) (hacc : accept f' h r gs) :
    Marked T (Subgroup.zpowers h) r :=
  accept_sound hf h hs.1 hs.2.1 hs.2.2 r gs hacc

/-- Case Z: if `T ≤ ⟨h⟩`, nothing is accepted. -/
theorem not_accept_of_le {l : ℕ} {f' : U4 p → Bits l} {T : Subgroup (U4 p)} (hf : Hides f' T)
    {h : U4 p} (hs : Std h) (hle : T ≤ Subgroup.zpowers h) (r : (ZMod p)ˣ) (gs : Fin 6 → U4 p) :
    ¬ accept f' h r gs := fun hacc =>
  not_marked_of_le hle r (accept_marked hf hs r gs hacc)

/-- Case S: acceptance forces the ratio to be the direction. -/
theorem accept_eq_dir {l : ℕ} {f' : U4 p → Bits l} {T : Subgroup (U4 p)} (hf : Hides f' T)
    {h : U4 p} (hs : Std h) {r0 : (ZMod p)ˣ} (hd : Direction T (Subgroup.zpowers h) r0)
    (r : (ZMod p)ˣ) (gs : Fin 6 → U4 p) (hacc : accept f' h r gs) : r = r0 :=
  (marked_unique hd r).mp (accept_marked hf hs r gs hacc)

/-- Case S: a generating list of the hidden subgroup at the direction is accepted. -/
theorem accept_of_gen {l : ℕ} {f' : U4 p → Bits l} {T : Subgroup (U4 p)} (hf : Hides f' T)
    {h : U4 p} (hs : Std h) {r0 : (ZMod p)ˣ} (hd : Direction T (Subgroup.zpowers h) r0)
    (gs : Fin 6 → U4 p) (hgen : Subgroup.closure (Set.range gs) = hiddenAt T r0) :
    accept f' h r0 gs :=
  accept_complete hf h hs.1 hs.2.1 hs.2.2 r0 gs hgen ((marked_unique hd r0).mpr rfl)

end U03W3
