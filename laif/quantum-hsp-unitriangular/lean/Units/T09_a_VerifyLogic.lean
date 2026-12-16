import Mathlib
import UnitriHSPMain
import Targets.QModel
import Targets.Hyp

/-!
# T09_a_VerifyLogic: the acceptance test on generators

For a residual oracle `f'` hiding `T`, a known generator `h₁` in `U₄'` (entries `b1 = z = c2 = 0`), a unit `r`
and six candidate generators `gs` of a subgroup of the line `F_(1,1)`, define
`accept` as: some `x_i = σ_{r⁻¹} (gs i)` lies in `F_(1,r)`, is not in `⟨h₁⟩` and has `f'(1) = f'(x_i)`.
(i) Membership in `⟨h₁⟩` is the linear test `b1 = z = c2 = 0` and `(b2, c1, a) ∈ F_p · (b2, c1, a)(h₁)`.
(ii) Soundness: acceptance implies `Marked T ⟨h₁⟩ r`. (iii) Completeness: if the generators generate
`hiddenAt T r` and `Marked T ⟨h₁⟩ r` then some generator is accepted.
Proof: README Section 3 (one query `f(x) = f(e)` verifies an element outside the known part),
Lean `verify_sound`, `verify_complete`.
-/

namespace Targets
open UnitriHSP
open scoped Classical

/-- The candidate point of generator `g` at ratio `r`. -/
noncomputable def cand {p : ℕ} [Fact p.Prime] (r : (ZMod p)ˣ) (g : U4 p) : U4 p := sigma ((r : ZMod p)⁻¹) g

/-- Linear membership test for the known part. -/
def inKnown {p : ℕ} [Fact p.Prime] (h₁ x : U4 p) : Prop :=
  x.b1 = 0 ∧ x.z = 0 ∧ x.c2 = 0 ∧ ∃ k : ZMod p, x.b2 = k * h₁.b2 ∧ x.c1 = k * h₁.c1 ∧ x.a = k * h₁.a

/-- Acceptance of a list of six generators. -/
def accept {p : ℕ} [Fact p.Prime] {l : ℕ} (f' : U4 p → Bits l) (h₁ : U4 p) (r : (ZMod p)ˣ)
    (gs : Fin 6 → U4 p) : Prop :=
  ∃ i, inF (r : ZMod p) (cand r (gs i)) ∧ ¬ inKnown h₁ (cand r (gs i)) ∧ f' 1 = f' (cand r (gs i))

/-- Powers of an element with `b1 = z = c2 = 0` in coordinates. -/
theorem zpow_known {p : ℕ} [Fact p.Prime] (h : U4 p) (h0 : h.b1 = 0) (h2 : h.z = 0) (h3 : h.c2 = 0) (n : ℤ) :
    h ^ n = ⟨0, 0, 0, n * h.b2, n * h.c1, n * h.a⟩ := by
  have hm : ∀ x : U4 p, x.b1 = 0 → x.z = 0 → x.c2 = 0 → x * h = mul x h := fun _ _ _ _ => rfl
  induction n using Int.induction_on with
  | zero => ext <;> simp <;> rfl
  | succ k ih =>
    rw [zpow_add_one, ih]
    change mul _ h = _
    ext <;> simp [mul, h0, h2, h3] <;> ring
  | pred k ih =>
    rw [zpow_sub_one, ih]
    change mul _ (inverse h) = _
    ext <;> simp [mul, inverse, h0, h2, h3] <;> ring

theorem mem_known_iff {p : ℕ} [Fact p.Prime] (h₁ x : U4 p) (h0 : h₁.b1 = 0) (h2 : h₁.z = 0) (h3 : h₁.c2 = 0) :
    x ∈ Subgroup.zpowers h₁ ↔ inKnown h₁ x := by
  constructor
  · rintro ⟨n, rfl⟩
    show inKnown h₁ (h₁ ^ n)
    rw [zpow_known h₁ h0 h2 h3]
    exact ⟨rfl, rfl, rfl, (n : ZMod p), rfl, rfl, rfl⟩
  · rintro ⟨e1, e2, e3, k, e4, e5, e6⟩
    refine ⟨(k.val : ℤ), ?_⟩
    show h₁ ^ (k.val : ℤ) = x
    rw [zpow_known h₁ h0 h2 h3]
    have hk : ((k.val : ℤ) : ZMod p) = k := by simp
    ext <;> simp [hk, e1, e2, e3, e4, e5, e6]

theorem cand_mem {p : ℕ} [Fact p.Prime] {T : Subgroup (U4 p)} (r : (ZMod p)ˣ) (g : U4 p)
    (hg : g ∈ hiddenAt T r) : cand r g ∈ T ⊓ line (r : ZMod p) := by
  obtain ⟨y, hy, rfl⟩ := hg
  have : cand r ((conjugate r).toMonoidHom y) = y := (conjugate r).symm_apply_apply y
  rw [this]; exact hy

theorem accept_sound {p : ℕ} [Fact p.Prime] {l : ℕ} {f' : U4 p → Bits l} {T : Subgroup (U4 p)}
    (hf : Hides f' T) (h₁ : U4 p) (h0 : h₁.b1 = 0) (h2 : h₁.z = 0) (h3 : h₁.c2 = 0)
    (r : (ZMod p)ˣ) (gs : Fin 6 → U4 p) (hacc : accept f' h₁ r gs) :
    Marked T (Subgroup.zpowers h₁) r := by
  obtain ⟨i, hi, hn, he⟩ := hacc
  have hm := (hf 1 _).mp he
  rw [inv_one, one_mul] at hm
  exact ⟨_, ⟨hm, hi⟩, fun hx => hn ((mem_known_iff h₁ _ h0 h2 h3).mp hx)⟩

theorem accept_complete {p : ℕ} [Fact p.Prime] {l : ℕ} {f' : U4 p → Bits l} {T : Subgroup (U4 p)}
    (hf : Hides f' T) (h₁ : U4 p) (h0 : h₁.b1 = 0) (h2 : h₁.z = 0) (h3 : h₁.c2 = 0)
    (r : (ZMod p)ˣ) (gs : Fin 6 → U4 p)
    (hgen : Subgroup.closure (Set.range gs) = hiddenAt T r)
    (hm : Marked T (Subgroup.zpowers h₁) r) : accept f' h₁ r gs := by
  by_contra hne
  have hgs : ∀ i, gs i ∈ hiddenAt T r := fun i => hgen ▸ Subgroup.subset_closure ⟨i, rfl⟩
  have key : ∀ i, gs i ∈ (Subgroup.zpowers h₁).map (conjugate r).toMonoidHom := by
    intro i
    have hc := cand_mem r (gs i) (hgs i)
    have hfe : f' 1 = f' (cand r (gs i)) := (hf 1 _).mpr (by rw [inv_one, one_mul]; exact hc.1)
    have hk : cand r (gs i) ∈ Subgroup.zpowers h₁ := by
      by_contra hn
      exact hne ⟨i, hc.2, fun hk => hn ((mem_known_iff h₁ _ h0 h2 h3).mpr hk), hfe⟩
    refine ⟨cand r (gs i), hk, ?_⟩
    exact (conjugate r).apply_symm_apply (gs i)
  obtain ⟨x, hx, hn⟩ := hm
  have h1 : (conjugate r).toMonoidHom x ∈ hiddenAt T r := ⟨x, hx, rfl⟩
  rw [← hgen] at h1
  have h2' := (Subgroup.closure_le _ |>.mpr (by rintro _ ⟨i, rfl⟩; exact key i)) h1
  obtain ⟨y, hy, he⟩ := h2'
  have : y = x := (conjugate r).injective he
  exact hn (this ▸ hy)

/-- Non-vacuity (p = 5): the cyclic subgroup of `(2, 1, 1, 0, 0, 0)` has marked direction 3, and the
generator `σ_3 g` is accepted for `T = ⟨g⟩`. -/
theorem accept_instance :
    let g : U4 5 := ⟨2, 1, 1, 0, 0, 0⟩
    Marked (Subgroup.zpowers g) (Subgroup.zpowers (1 : U4 5)) (Units.mk0 3 (by decide)) := by
  intro g
  refine ⟨g, ⟨Subgroup.mem_zpowers g, ?_⟩, ?_⟩
  · show inF (3 : ZMod 5) g
    exact show (1 : ZMod 5) = 3 * 2 by decide
  · rw [Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot]
    intro h
    have := congrArg U4.b1 h
    revert this; decide

/-- A wrong ratio is never accepted (p = 5, ratio 2). -/
theorem not_marked_wrong :
    let g : U4 5 := ⟨2, 1, 1, 0, 0, 0⟩
    ¬ Marked (Subgroup.zpowers g) (Subgroup.zpowers (1 : U4 5)) (Units.mk0 2 (by decide)) := by
  intro g
  rintro ⟨x, ⟨hx, hl⟩, hn⟩
  apply hn
  rw [Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot]
  obtain ⟨k, rfl⟩ := (mem_cyclic (p := 5) (by norm_num)).mp hx
  have hl' : inF (2 : ZMod 5) (pw g k) := hl
  by_cases hk : (k : ZMod 5) = 0
  · exact pw_cast_zero (by norm_num) g k hk
  · have := (pw_inF_iff g 2 k hk).mp hl'
    exact absurd this (by decide)

end Targets
