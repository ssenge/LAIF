import U10C2_Main
import U10C3a_Main

/-!
# Relabelling reversible gate lists as quantum gates

A reversible circuit `List RG` on bit addresses is turned into a list of NOT, CNOT and Toffoli gates by
an injective relabelling `σ : ℕ → ℕ` of the addresses.  The classical action is preserved:
the bit `σ i` of the result is the bit `i` of the original circuit applied to `w ∘ σ`, and all bits outside
the image of the used addresses are unchanged.
-/

namespace U10R6

open U10C2 U10C3a

/-- Relabel one reversible gate. -/
def trG (σ : ℕ → ℕ) : RG → Gate
  | .not t => Gate.not (σ t)
  | .cnot p t => Gate.cnot (σ p) (σ t)
  | .tof p q t => Gate.toff (σ p) (σ q) (σ t)

/-- Relabel a reversible circuit. -/
def translate (σ : ℕ → ℕ) (C : List RG) : List Gate := C.map (trG σ)

lemma length_translate (σ : ℕ → ℕ) (C : List RG) : (translate σ C).length = C.length := by
  simp [translate]

lemma translate_classical (σ : ℕ → ℕ) (C : List RG) : ∀ g ∈ translate σ C, g.IsClassical := by
  intro g hg
  simp only [translate, List.mem_map] at hg
  obtain ⟨r, _, rfl⟩ := hg
  cases r <;> trivial

/-- Gate-wise: the relabelled gate acts on `w ∘ σ`-coordinates as the original gate. -/
lemma cls_trG {σ : ℕ → ℕ} (hσ : Function.Injective σ) {m : ℕ} {g : RG} (hg : g.Wf m) (w : ℕ → Bool) :
    (∀ i, (Gate.cls (trG σ g) w) (σ i) = g.run (w ∘ σ) i) ∧
    (∀ k, (∀ i, σ i ≠ k) → Gate.cls (trG σ g) w k = w k) := by
  cases g with
  | not t =>
    refine ⟨fun i => ?_, fun k hk => ?_⟩
    · by_cases h : i = t <;> simp [trG, Gate.cls, RG.run, Function.update_apply, h, hσ.eq_iff]
    · have : k ≠ σ t := fun e => hk t e.symm
      simp [trG, Gate.cls, Function.update_apply, this]
  | cnot p t =>
    obtain ⟨_, _, hpt⟩ := hg
    have hs : σ p ≠ σ t := fun e => hpt (hσ e)
    refine ⟨fun i => ?_, fun k hk => ?_⟩
    · by_cases h : i = t <;> simp [trG, Gate.cls, RG.run, Function.update_apply, h, hσ.eq_iff, hs, hpt]
    · have : k ≠ σ t := fun e => hk t e.symm
      simp [trG, Gate.cls, Function.update_apply, this, hs, hpt]
  | tof p q t =>
    obtain ⟨_, _, _, hpq, hpt, hqt⟩ := hg
    have h1 : σ p ≠ σ t := fun e => hpt (hσ e)
    have h2 : σ q ≠ σ t := fun e => hqt (hσ e)
    refine ⟨fun i => ?_, fun k hk => ?_⟩
    · by_cases h : i = t <;> simp [trG, Gate.cls, RG.run, Function.update_apply, h, hσ.eq_iff, h1, h2, hpt, hqt]
    · have : k ≠ σ t := fun e => hk t e.symm
      simp [trG, Gate.cls, Function.update_apply, this, h1, h2, hpt, hqt]

/-- Classical action of a relabelled circuit. -/
lemma fwd_translate {σ : ℕ → ℕ} (hσ : Function.Injective σ) {m : ℕ} :
    ∀ (C : List RG), (∀ g ∈ C, g.Wf m) → ∀ w : ℕ → Bool,
      (∀ i, fwd (translate σ C) w (σ i) = runR C (w ∘ σ) i) ∧
      (∀ k, (∀ i, σ i ≠ k) → fwd (translate σ C) w k = w k)
  | [], _, w => ⟨fun _ => rfl, fun _ _ => rfl⟩
  | g :: C, h, w => by
    have hg := h g (List.mem_cons_self ..)
    have hC : ∀ g' ∈ C, g'.Wf m := fun g' hg' => h g' (List.mem_cons_of_mem _ hg')
    obtain ⟨a1, a2⟩ := cls_trG hσ hg w
    obtain ⟨b1, b2⟩ := fwd_translate hσ C hC (Gate.cls (trG σ g) w)
    have e : (Gate.cls (trG σ g) w) ∘ σ = g.run (w ∘ σ) := funext a1
    refine ⟨fun i => ?_, fun k hk => ?_⟩
    · simp only [translate, List.map_cons, fwd, List.foldl_cons] at b1 ⊢
      rw [b1 i, e]; rfl
    · simp only [translate, List.map_cons, fwd, List.foldl_cons] at b2 ⊢
      rw [b2 k hk, a2 k hk]

end U10R6
