import Mathlib
import HctrA
import SimonHCTR.Collision
import SimonHCTR.Tail
/-!
# Propositions 7 (HCTR2) and 8 (CHCTR): probability combination

STATEMENTS (main theorems, in the order of the file):
* `prop7_prob`: for HCTR2 and every shift `(a, δ)` with `a + λ δ ≠ 0`
  (that is, outside the hidden subgroup), `p(t) ≤ Δ(E) / 2^n`, where
  `p(t) = Pr_{(M,N)} [g (M + a, N + δ) = g (M, N)]` (`collProb (gp k) (a, δ)`).
* `prop7`: for `n = 128`, a fraction below `2^{-460}` of the permutations has `Δ ≥ 2n`,
  and for all others `p(t) < 2n / 2^n`.
* `prop8_prob`: for CHCTR, if `λ₁ + λ₂` is onto (`w₁ ≠ w₂`) and `(u, w) ≠ 0`,
  `p(t) ≤ (Δ(E₁) + Φ(E₂) Δ(E₂)) / 2^n`; the three cases are `chctr_collision_cases`
  and the counts `chctr_Q_card`, `card_case3`.
* `prop8`: for `n = 128`, the failure set `badC W` (`Δ(E₁) ≥ 2n`, `Δ(E₂) ≥ 2n`,
  `Φ(E₂) ≥ n`, or the event `W ⊇ {w₁ = w₂}` of probability at most `2^{-n} + 2^{-256}`)
  has probability below `2^{-127}`; outside it `p(t) < (2n + 2n²)/2^n < 2^{-112}`.
* Non-vacuity: `prop7_content`, `prop8_content`, `lemma6_content`, `field128_content`,
  `W_content`.

DEPENDENCIES USED (taken as hypotheses, never `axiom`; to be supplied by the module `HctrA`):
* `Lemma6Delta K n`: `#{π : Perm K | Δ(π) ≥ 2m} · m! ≤ 2^{2n} · |Perm K|` for `1 ≤ m ≤ 2^{n-2}`.
* `Lemma6Phi K n`: `#{π : Perm K | Φ(π) ≥ m} · m! ≤ 2^{n+m} · |Perm K|` for `1 ≤ m ≤ 2^{n-2}`.
-/
namespace HctrC
open Finset

section Fiber
variable {A B : Type*} [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B] [DecidableEq B]

/-- Uniform fibres of a surjective homomorphism: the affine map `x ↦ ψ x + c` pulls back the
uniform law of `B` to the uniform law of `A`. -/
theorem card_filter_affine (ψ : A →+ B) (hψ : Function.Surjective ψ) (c : B) (P : B → Prop)
    [DecidablePred P] :
    (univ.filter (fun x => P (ψ x + c))).card * Fintype.card B =
      Fintype.card A * (univ.filter P).card := by
  set k := (univ.filter (fun x => ψ x = 0)).card with hk
  have hfib : ∀ b : B, (univ.filter (fun x => ψ x + c = b)).card = k := by
    intro b
    have h1 : (univ.filter (fun x => ψ x + c = b)) = univ.filter (fun x => ψ x = b - c) := by
      ext x; simp [eq_sub_iff_add_eq]
    rw [h1]
    exact AddMonoidHom.card_fiber_eq_of_mem_range ψ (hψ _) (hψ _)
  have hA : Fintype.card A = Fintype.card B * k := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fun x => ψ x + c)
      (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
    simp [hfib]
  have hS : (univ.filter (fun x => P (ψ x + c))).card = (univ.filter P).card * k := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x => ψ x + c) (t := univ.filter P)
      (fun x hx => by simpa using hx)]
    have : ∀ b ∈ univ.filter P,
        ((univ.filter (fun x => P (ψ x + c))).filter (fun x => ψ x + c = b)).card = k := by
      intro b hb
      have : (univ.filter (fun x => P (ψ x + c))).filter (fun x => ψ x + c = b) =
          univ.filter (fun x => ψ x + c = b) := by
        ext x; simp only [mem_filter, mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro h; refine ⟨?_, h⟩; rw [h]; simpa using hb
      rw [this, hfib]
    rw [Finset.sum_congr rfl this]; simp
  rw [hS, hA]; ring

end Fiber


/-! ## Differential counts and collision probability -/

section Defs
variable {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]

/-- `Δ(E) = max_{a ≠ 0, b} #{y : E y + E (y + a) = b}` (Section 5 of the written proof). -/
def deltaMax (E : K → K) : ℕ :=
  ((univ : Finset K).filter (fun a => a ≠ 0) ×ˢ (univ : Finset K)).sup
    (fun p => (univ.filter (fun y => E y + E (y + p.1) = p.2)).card)

/-- `Φ(E) = max_v #{y : y + E y = v}`. -/
def phiMax (E : K → K) : ℕ :=
  (univ : Finset K).sup (fun v => (univ.filter (fun y => y + E y = v)).card)

theorem card_diff_le_deltaMax (E : K → K) {a : K} (ha : a ≠ 0) (b : K) :
    (univ.filter (fun y => E y + E (y + a) = b)).card ≤ deltaMax E := by
  unfold deltaMax
  exact Finset.le_sup (f := fun p : K × K => (univ.filter (fun y => E y + E (y + p.1) = p.2)).card)
    (s := (univ : Finset K).filter (fun a => a ≠ 0) ×ˢ (univ : Finset K)) (b := (a, b))
    (by simp [ha])

theorem card_fix_le_phiMax (E : K → K) (v : K) :
    (univ.filter (fun y => y + E y = v)).card ≤ phiMax E :=
  Finset.le_sup (f := fun v : K => (univ.filter (fun y => y + E y = v)).card) (mem_univ v)

theorem one_le_phiMax [Nonempty K] (E : K → K) : 1 ≤ phiMax E := by
  obtain ⟨y⟩ := ‹Nonempty K›
  refine le_trans ?_ (card_fix_le_phiMax E (y + E y))
  exact Finset.card_pos.2 ⟨y, by simp⟩

/-- The collision probability `p(t) = Pr_x [g (x + t) = g x]` for `x` uniform. -/
noncomputable def collProb {X R : Type*} [AddCommGroup X] [Fintype X] [DecidableEq R]
    (g : X → R) (t : X) : ℝ :=
  ((univ.filter (fun x => g (x + t) = g x)).card : ℝ) / Fintype.card X

end Defs


/-! ## Proposition 7 (HCTR2) -/

section Prop7
open SimonHCTR
variable {K : Type*} [CommRing K] [CharP K 2] [Fintype K] [DecidableEq K] {l : ℕ}

/-- `g = Enc + id` of HCTR2 as a function on the pairs `x = (M, N)`. -/
def gp (k : HCTR2Key K l) (x : K × (Fin l → K)) : K × (Fin l → K) := k.g x.1 x.2

/-- The homomorphism `(M, N) ↦ M + λ N`; `M + H N = ψ (M, N) + c`. -/
def psi2 (k : HCTR2Key K l) : K × (Fin l → K) →+ K :=
  AddMonoidHom.fst _ _ + k.lam.comp (AddMonoidHom.snd _ _)

theorem psi2_surj (k : HCTR2Key K l) : Function.Surjective (psi2 k) := by
  intro y; exact ⟨(y, 0), by simp [psi2]⟩

/-- A shift `t = (a, δ)` lies outside the hidden subgroup `S` of HCTR2 iff
`u = a + λ δ ≠ 0`. -/
theorem prop7_count [NeZero l] (k : HCTR2Key K l) (hX : Function.Injective (fun S => k.X S 0))
    (a : K) (δ : Fin l → K) (hu : a + k.lam δ ≠ 0) :
    (univ.filter (fun x : K × (Fin l → K) => gp k (x + (a, δ)) = gp k x)).card *
        Fintype.card K ≤
      deltaMax k.E * Fintype.card (K × (Fin l → K)) := by
  have key : (univ.filter (fun x : K × (Fin l → K) => gp k (x + (a, δ)) = gp k x)) =
      univ.filter (fun x : K × (Fin l → K) =>
        (fun y => k.E y + k.E (y + (a + k.lam δ)) = a + k.lam δ) (psi2 k x + k.c)) := by
    refine Finset.filter_congr (fun x _ => ?_)
    have : x.1 + k.H x.2 = psi2 k x + k.c := by
      simp [psi2, HCTR2Key.H]; abel
    show k.g (x.1 + a) (x.2 + δ) = k.g x.1 x.2 ↔ _
    rw [k.g_collision_iff hX x.1 a x.2 δ, this]
  rw [key, card_filter_affine (psi2 k) (psi2_surj k) k.c
    (fun y => k.E y + k.E (y + (a + k.lam δ)) = a + k.lam δ)]
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ (card_diff_le_deltaMax k.E hu _)

/-- Proposition 7: `p(t) ≤ Δ(E) / 2^n` for every shift `t ∉ S`. -/
theorem prop7_prob [NeZero l] (k : HCTR2Key K l) (hX : Function.Injective (fun S => k.X S 0))
    (a : K) (δ : Fin l → K) (hu : a + k.lam δ ≠ 0) :
    collProb (gp k) (a, δ) ≤ (deltaMax k.E : ℝ) / Fintype.card K := by
  unfold collProb
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hA : (0 : ℝ) < Fintype.card (K × (Fin l → K)) := by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ hA hK]
  exact_mod_cast (by simpa [mul_comm] using prop7_count k hX a δ hu)

end Prop7


/-! ## Proposition 8 (CHCTR): counting -/

section Prop8
open SimonHCTR
variable {K : Type*} [CommRing K] [CharP K 2] [Fintype K] [DecidableEq K] {l : ℕ}

theorem card_filter_shift (c : K) (P : K → Prop) [DecidablePred P] :
    (univ.filter (fun z => P (z + c))).card = (univ.filter P).card :=
  Finset.card_equiv (Equiv.addRight c) (by simp)

theorem card_filter_prod (Q : K → K → Prop) [∀ y z, Decidable (Q y z)] :
    (univ.filter (fun p : K × K => Q p.1 p.2)).card =
      ∑ y, (univ.filter (fun z => Q y z)).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.card_filter]

/-- Case 3, fixed `y`: the number of `z` with `E₂ σ + E₂ (σ + γ) = Δ`, `σ = S₂ m + 1`,
`m = z + c`, is at most `Φ(E₂) Δ(E₂)`. -/
theorem card_case3 (E : K → K) (L c γ D : K) (hγ : γ ≠ 0) :
    (univ.filter (fun z : K =>
      E (z + c + E (z + c) + L + 1) + E (z + c + E (z + c) + L + 1 + γ) = D)).card ≤
      phiMax E * deltaMax E := by
  rw [card_filter_shift c (fun m => E (m + E m + L + 1) + E (m + E m + L + 1 + γ) = D)]
  set σ : K → K := fun m => m + E m + L + 1 with hσ
  set s := univ.filter (fun m : K => E (σ m) + E (σ m + γ) = D) with hs
  have h1 : s.card ≤ phiMax E * (s.image σ).card := by
    apply Finset.card_le_mul_card_image
    intro a _
    refine le_trans (Finset.card_le_card ?_) (card_fix_le_phiMax E (a + L + 1))
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hσ] at hm ⊢
    have := hm.2
    char2_lc this
  have h2 : (s.image σ).card ≤ deltaMax E := by
    refine le_trans (Finset.card_le_card ?_) (card_diff_le_deltaMax E hγ D)
    intro x hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hx
    simpa [hs] using hm
  exact le_trans h1 (Nat.mul_le_mul_left _ h2)


variable (k1 k2 : HCTR2Key K l)

theorem chctrMid_eq (y z : K) :
    chctrMid k1 k2 y z =
      z + (k1.E y + (k1.lam + k2.lam) (k1.X (k1.Sval y)) + (k1.c + k2.c)) := by
  unfold chctrMid; abel

/-- The collision count of `Φ` in the quotient coordinates `(y, z)` for the shift `(u, w) ≠ 0`:
at most `2^n (Δ(E₁) + Φ(E₂) Δ(E₂))` of the `2^{2n}` points collide. -/
theorem chctr_Q_card [NeZero l]
    (hE1 : Function.Injective k1.E) (hE2 : Function.Injective k2.E)
    (hX1 : ∀ S, k1.X S 0 = k1.E (S + 1)) (hX2 : ∀ S, k2.X S 0 = k2.E (S + 1))
    (u w : K) (huw : u ≠ 0 ∨ w ≠ 0) :
    (univ.filter (fun p : K × K =>
        chctrPhi k1 k2 (p.1 + u) (p.2 + w) = chctrPhi k1 k2 p.1 p.2)).card ≤
      Fintype.card K * (deltaMax k1.E + phiMax k2.E * deltaMax k2.E) := by
  rw [card_filter_prod (fun y z => chctrPhi k1 k2 (y + u) (z + w) = chctrPhi k1 k2 y z)]
  have hΦ := one_le_phiMax (K := K) k2.E
  have hK : ∀ y : K, (univ.filter (fun z : K =>
      chctrPhi k1 k2 (y + u) (z + w) = chctrPhi k1 k2 y z)).card ≤ Fintype.card K := fun y =>
    by simpa using Finset.card_filter_le (univ : Finset K) _
  by_cases hu : u = 0
  · -- case 1
    have hw : w ≠ 0 := by tauto
    have hy : ∀ y : K, (univ.filter (fun z : K =>
        chctrPhi k1 k2 (y + u) (z + w) = chctrPhi k1 k2 y z)).card ≤ deltaMax k2.E := by
      intro y
      have hsub : (univ.filter (fun z : K =>
          chctrPhi k1 k2 (y + u) (z + w) = chctrPhi k1 k2 y z)) ⊆
          univ.filter (fun z : K => (fun m => k2.E m + k2.E (m + w) = w)
            (z + (k1.E y + (k1.lam + k2.lam) (k1.X (k1.Sval y)) + (k1.c + k2.c)))) := by
        intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        rcases chctr_collision_cases k1 k2 hE1 hE2 hX1 hX2 y z u w hz with h | h | h
        · rw [chctrMid_eq] at h; exact h.2
        · exact absurd h.1 (by simp [hu])
        · exact absurd h.1 (by simp [hu])
      refine le_trans (Finset.card_le_card hsub) ?_
      rw [card_filter_shift (k1.E y + (k1.lam + k2.lam) (k1.X (k1.Sval y)) + (k1.c + k2.c))
        (fun m => k2.E m + k2.E (m + w) = w)]
      exact card_diff_le_deltaMax k2.E hw w
    calc _ ≤ ∑ _y : K, deltaMax k2.E := Finset.sum_le_sum (fun y _ => hy y)
      _ = Fintype.card K * deltaMax k2.E := by simp
      _ ≤ _ := by
        apply Nat.mul_le_mul_left
        calc deltaMax k2.E = 1 * deltaMax k2.E := (one_mul _).symm
          _ ≤ phiMax k2.E * deltaMax k2.E := Nat.mul_le_mul_right _ hΦ
          _ ≤ _ := Nat.le_add_left _ _
  · -- cases 2 and 3
    have hy : ∀ y : K, (univ.filter (fun z : K =>
        chctrPhi k1 k2 (y + u) (z + w) = chctrPhi k1 k2 y z)).card ≤
        (if k1.E y + k1.E (y + u) = u then Fintype.card K else 0) +
          phiMax k2.E * deltaMax k2.E := by
      intro y
      by_cases hD : k1.E y + k1.E (y + u) = u
      · rw [if_pos hD]; exact le_trans (hK y) (Nat.le_add_right _ _)
      · rw [if_neg hD, zero_add]
        by_cases hγ : chctrGamma k1 k2 y u = 0
        · have : (univ.filter (fun z : K =>
              chctrPhi k1 k2 (y + u) (z + w) = chctrPhi k1 k2 y z)) = ∅ := by
            refine Finset.filter_eq_empty_iff.2 (fun z _ hz => ?_)
            rcases chctr_collision_cases k1 k2 hE1 hE2 hX1 hX2 y z u w hz with h | h | h
            · exact hu h.1
            · exact hD h.2
            · exact h.2.1 hγ
          rw [this]; simp
        · refine le_trans (Finset.card_le_card ?_)
            (card_case3 k2.E k2.L (k1.E y + (k1.lam + k2.lam) (k1.X (k1.Sval y)) + (k1.c + k2.c))
              (chctrGamma k1 k2 y u) (k1.X (k1.Sval y) 0 + k1.X (k1.Sval (y + u)) 0) hγ)
          intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          rcases chctr_collision_cases k1 k2 hE1 hE2 hX1 hX2 y z u w hz with h | h | h
          · exact absurd h.1 hu
          · exact absurd h.2 hD
          · have := h.2.2.2
            rw [chctrMid_eq] at this
            simpa only [HCTR2Key.Sval] using this
    calc _ ≤ ∑ y : K, ((if k1.E y + k1.E (y + u) = u then Fintype.card K else 0) +
          phiMax k2.E * deltaMax k2.E) := Finset.sum_le_sum (fun y _ => hy y)
      _ = (univ.filter (fun y : K => k1.E y + k1.E (y + u) = u)).card * Fintype.card K +
          Fintype.card K * (phiMax k2.E * deltaMax k2.E) := by
        rw [Finset.sum_add_distrib]; simp [Finset.sum_ite]
      _ ≤ Fintype.card K * deltaMax k1.E + Fintype.card K * (phiMax k2.E * deltaMax k2.E) := by
        apply Nat.add_le_add_right
        rw [mul_comm]; exact Nat.mul_le_mul_left _ (card_diff_le_deltaMax k1.E hu u)
      _ = _ := by ring


/-- `g = Enc + id` of CHCTR as a function on the pairs `x = (M, N)`. -/
def gC (x : K × (Fin l → K)) : K × (Fin l → K) := chctrEnc k1 k2 x.1 x.2 + x

/-- The linear part of `(M, N) ↦ (y, z) = (M + H₁ N, (λ₁ + λ₂) N)`. -/
def psi8 : K × (Fin l → K) →+ K × K :=
  AddMonoidHom.prod (AddMonoidHom.fst _ _ + k1.lam.comp (AddMonoidHom.snd _ _))
    ((k1.lam + k2.lam).comp (AddMonoidHom.snd _ _))

/-- The quotient map is onto exactly when `λ₁ + λ₂` is onto (the condition `w₁ ≠ w₂`). -/
theorem psi8_surj (hΛ : Function.Surjective (k1.lam + k2.lam)) :
    Function.Surjective (psi8 k1 k2) := by
  rintro ⟨y, z⟩
  obtain ⟨N, hN⟩ := hΛ z
  refine ⟨(y + k1.lam N, N), ?_⟩
  simp only [psi8, AddMonoidHom.prod_apply, AddMonoidHom.add_apply, AddMonoidHom.coe_fst,
    AddMonoidHom.coe_comp, AddMonoidHom.coe_snd, Function.comp_apply, Prod.mk.injEq]
  refine ⟨?_, hN⟩
  have : (y + k1.lam N) + k1.lam N = y := add_add_cancel_right _ _
  simpa using this

/-- Proposition 8, counting over `(M, N)`. A shift `t = (a, δ)` lies outside `S_C` iff
`(u, w) = (a + λ₁ δ, (λ₁ + λ₂) δ) ≠ 0`. -/
theorem prop8_count [NeZero l]
    (hE1 : Function.Injective k1.E) (hE2 : Function.Injective k2.E)
    (hX1 : ∀ S, k1.X S 0 = k1.E (S + 1)) (hX2 : ∀ S, k2.X S 0 = k2.E (S + 1))
    (hΛ : Function.Surjective (k1.lam + k2.lam)) (a : K) (δ : Fin l → K)
    (huw : a + k1.lam δ ≠ 0 ∨ (k1.lam + k2.lam) δ ≠ 0) :
    (univ.filter (fun x : K × (Fin l → K) => gC k1 k2 (x + (a, δ)) = gC k1 k2 x)).card *
        Fintype.card (K × K) ≤
      (deltaMax k1.E + phiMax k2.E * deltaMax k2.E) * Fintype.card (K × (Fin l → K)) *
        Fintype.card K := by
  set u := a + k1.lam δ with hu
  set w := (k1.lam + k2.lam) δ with hw
  have key : (univ.filter (fun x : K × (Fin l → K) => gC k1 k2 (x + (a, δ)) = gC k1 k2 x)) =
      univ.filter (fun x : K × (Fin l → K) =>
        (fun p : K × K => chctrPhi k1 k2 (p.1 + u) (p.2 + w) = chctrPhi k1 k2 p.1 p.2)
          (psi8 k1 k2 x + (k1.c, 0))) := by
    refine Finset.filter_congr (fun x _ => ?_)
    have h1 : gC k1 k2 (x + (a, δ)) =
        chctrPhi k1 k2 (x.1 + a + k1.H (x.2 + δ)) (k1.lam (x.2 + δ) + k2.lam (x.2 + δ)) :=
      chctr_g_eq k1 k2 (x.1 + a) (x.2 + δ)
    have h2 : gC k1 k2 x = chctrPhi k1 k2 (x.1 + k1.H x.2) (k1.lam x.2 + k2.lam x.2) :=
      chctr_g_eq k1 k2 x.1 x.2
    have e1 : x.1 + a + k1.H (x.2 + δ) = (psi8 k1 k2 x + (k1.c, 0)).1 + u := by
      simp [psi8, HCTR2Key.H_add, HCTR2Key.H, hu]; abel
    have e2 : k1.lam (x.2 + δ) + k2.lam (x.2 + δ) = (psi8 k1 k2 x + (k1.c, 0)).2 + w := by
      simp [psi8, hw, map_add]; abel
    have e3 : x.1 + k1.H x.2 = (psi8 k1 k2 x + (k1.c, 0)).1 := by
      simp [psi8, HCTR2Key.H]; abel
    have e4 : k1.lam x.2 + k2.lam x.2 = (psi8 k1 k2 x + (k1.c, 0)).2 := by
      simp [psi8]
    show gC k1 k2 (x + (a, δ)) = gC k1 k2 x ↔ _
    rw [h1, h2, e1, e2, e3, e4]
  rw [key, card_filter_affine (psi8 k1 k2) (psi8_surj k1 k2 hΛ) (k1.c, 0)
    (fun p : K × K => chctrPhi k1 k2 (p.1 + u) (p.2 + w) = chctrPhi k1 k2 p.1 p.2)]
  have hQ := chctr_Q_card k1 k2 hE1 hE2 hX1 hX2 u w huw
  calc Fintype.card (K × (Fin l → K)) * _ ≤ Fintype.card (K × (Fin l → K)) *
        (Fintype.card K * (deltaMax k1.E + phiMax k2.E * deltaMax k2.E)) :=
        Nat.mul_le_mul_left _ hQ
    _ = _ := by ring

/-- Proposition 8: `p(t) ≤ (Δ(E₁) + Φ(E₂) Δ(E₂)) / 2^n` for every shift `t ∉ S_C`. -/
theorem prop8_prob [NeZero l]
    (hE1 : Function.Injective k1.E) (hE2 : Function.Injective k2.E)
    (hX1 : ∀ S, k1.X S 0 = k1.E (S + 1)) (hX2 : ∀ S, k2.X S 0 = k2.E (S + 1))
    (hΛ : Function.Surjective (k1.lam + k2.lam)) (a : K) (δ : Fin l → K)
    (huw : a + k1.lam δ ≠ 0 ∨ (k1.lam + k2.lam) δ ≠ 0) :
    collProb (gC k1 k2) (a, δ) ≤
      ((deltaMax k1.E : ℝ) + phiMax k2.E * deltaMax k2.E) / Fintype.card K := by
  unfold collProb
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hA : (0 : ℝ) < Fintype.card (K × (Fin l → K)) := by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ hA hK]
  have h := prop8_count k1 k2 hE1 hE2 hX1 hX2 hΛ a δ huw
  rw [Fintype.card_prod K K] at h
  have hK' : 0 < Fintype.card K := Fintype.card_pos
  have h' : (univ.filter (fun x : K × (Fin l → K) => gC k1 k2 (x + (a, δ)) = gC k1 k2 x)).card *
      Fintype.card K ≤ (deltaMax k1.E + phiMax k2.E * deltaMax k2.E) *
        Fintype.card (K × (Fin l → K)) := by
    have : ((univ.filter (fun x : K × (Fin l → K) => gC k1 k2 (x + (a, δ)) = gC k1 k2 x)).card *
      Fintype.card K) * Fintype.card K ≤ ((deltaMax k1.E + phiMax k2.E * deltaMax k2.E) *
        Fintype.card (K × (Fin l → K))) * Fintype.card K := by
      calc _ = (univ.filter (fun x : K × (Fin l → K) => gC k1 k2 (x + (a, δ)) = gC k1 k2 x)).card *
            (Fintype.card K * Fintype.card K) := by ring
        _ ≤ _ := h
    exact Nat.le_of_mul_le_mul_right this hK'
  exact_mod_cast h'

end Prop8


/-! ## Failure probabilities (Lemma 6 enters as a hypothesis, `n = 128` numbers by `Tail`) -/

section Numbers
open SimonHCTR
variable {K : Type*} [CommRing K] [CharP K 2] [Fintype K] [DecidableEq K] {l : ℕ}

/-- Lemma 6 (first claim): for a uniform permutation of a set of `2^n` elements and `1 ≤ m ≤ 2^{n-2}`,
`Pr[Δ(π) ≥ 2m] ≤ 2^{2n} / m!`, stated as a count over `Equiv.Perm K`. -/
def Lemma6Delta (K : Type*) [AddCommGroup K] [Fintype K] [DecidableEq K] (n : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 2 ^ (n - 2) →
    (univ.filter (fun π : Equiv.Perm K => 2 * m ≤ deltaMax π)).card * m.factorial ≤
      2 ^ (2 * n) * Fintype.card (Equiv.Perm K)

/-- Lemma 6 (second claim): `Pr[Φ(π) ≥ m] ≤ 2^{n+m} / m!` for `1 ≤ m ≤ 2^{n-2}`. -/
def Lemma6Phi (K : Type*) [AddCommGroup K] [Fintype K] [DecidableEq K] (n : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 2 ^ (n - 2) →
    (univ.filter (fun π : Equiv.Perm K => m ≤ phiMax π)).card * m.factorial ≤
      2 ^ (n + m) * Fintype.card (Equiv.Perm K)

theorem tail_lt {c P F B T : ℕ} (hP : 0 < P) (h : c * F ≤ B * P) (hF : B * T < F) :
    c * T < P := by
  by_contra hge
  push_neg at hge
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp at hge; omega
  · have h1 : c * F ≤ c * (B * T) := calc
      c * F ≤ B * P := h
      _ ≤ B * (c * T) := Nat.mul_le_mul_left _ hge
      _ = c * (B * T) := by ring
    have := Nat.le_of_mul_le_mul_left h1 hc
    omega

theorem delta_tail_128 (hcard : Fintype.card K = 2 ^ 128) (h6 : Lemma6Delta K 128) :
    (univ.filter (fun π : Equiv.Perm K => 2 * 128 ≤ deltaMax π)).card * 2 ^ 460 <
      Fintype.card (Equiv.Perm K) := by
  have h := h6 128 (by norm_num) (by norm_num)
  exact tail_lt (Fintype.card_pos) h SimonHCTR.Tail.tail_delta

theorem phi_tail_128 (h6 : Lemma6Phi K 128) :
    (univ.filter (fun π : Equiv.Perm K => 128 ≤ phiMax π)).card * 2 ^ 460 <
      Fintype.card (Equiv.Perm K) := by
  have h := h6 128 (by norm_num) (by norm_num)
  have h2 : 2 ^ (128 + 128) * 2 ^ 460 < Nat.factorial 128 := by
    simpa using SimonHCTR.Tail.tail_delta
  exact tail_lt (Fintype.card_pos) h h2

/-- Proposition 7 with numbers (`n = 128`): outside the set of permutations with
`Δ(π) ≥ 2n` (a fraction below `2^{-460}` of all permutations), every shift `t ∉ S` has
`p(t) < 2n / 2^n`. -/
theorem prop7 (hcard : Fintype.card K = 2 ^ 128) (h6 : Lemma6Delta K 128) [NeZero l] :
    (univ.filter (fun π : Equiv.Perm K => 2 * 128 ≤ deltaMax π)).card * 2 ^ 460 <
        Fintype.card (Equiv.Perm K) ∧
      ∀ (π : Equiv.Perm K) (k : HCTR2Key K l), (⇑π = k.E) →
        Function.Injective (fun S => k.X S 0) → deltaMax π < 2 * 128 →
        ∀ (a : K) (δ : Fin l → K), a + k.lam δ ≠ 0 →
          collProb (gp k) (a, δ) < (2 * 128 : ℝ) / 2 ^ 128 := by
  refine ⟨delta_tail_128 hcard h6, ?_⟩
  intro π k hπ hX hΔ a δ hu
  have h1 := prop7_prob k hX a δ hu
  rw [← hπ] at h1
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have h2 : (deltaMax (⇑π) : ℝ) < 2 * 128 := by exact_mod_cast hΔ
  have hc : (Fintype.card K : ℝ) = 2 ^ 128 := by exact_mod_cast hcard
  calc _ ≤ _ := h1
    _ < (2 * 128 : ℝ) / Fintype.card K := by gcongr
    _ = _ := by rw [hc]


theorem chctr_eps_numeric : ((2 * 128 + 2 * 128 ^ 2 : ℝ)) / 2 ^ 128 < 1 / 2 ^ 112 := by
  norm_num

/-- The failure set of CHCTR over a pair of independent uniform permutations `(E₁, E₂)`:
`Δ(E₁) ≥ 2n`, or `Δ(E₂) ≥ 2n`, or `Φ(E₂) ≥ n`, or the event `W` (`w₁ = w₂`). -/
def badC (W : Equiv.Perm K → Equiv.Perm K → Prop) [∀ p q, Decidable (W p q)] :
    Finset (Equiv.Perm K × Equiv.Perm K) :=
  univ.filter (fun p => 2 * 128 ≤ deltaMax p.1 ∨ 2 * 128 ≤ deltaMax p.2 ∨
    128 ≤ phiMax p.2 ∨ W p.1 p.2)

set_option exponentiation.threshold 600 in
/-- Proposition 8 with numbers (`n = 128`).  The event `W` contains `w₁ = w₂`, and has
probability at most `2^{-n} + 2^{-256}`.  The failure set has probability below `2^{-127}`;
outside it, every shift `t ∉ S_C` has `p(t) < (2n + 2n²)/2^n < 2^{-112}`. -/
theorem prop8 (hcard : Fintype.card K = 2 ^ 128) (h6 : Lemma6Delta K 128)
    (h6' : Lemma6Phi K 128) (W : Equiv.Perm K → Equiv.Perm K → Prop)
    [∀ p q, Decidable (W p q)]
    (hW : (univ.filter (fun p : Equiv.Perm K × Equiv.Perm K => W p.1 p.2)).card * 2 ^ 256 ≤
      (2 ^ 128 + 1) * Fintype.card (Equiv.Perm K × Equiv.Perm K)) [NeZero l] :
    (badC W).card * 2 ^ 127 < Fintype.card (Equiv.Perm K × Equiv.Perm K) ∧
      ∀ (π1 π2 : Equiv.Perm K) (k1 k2 : HCTR2Key K l), (⇑π1 = k1.E) → (⇑π2 = k2.E) →
        (π1, π2) ∉ badC W →
        (∀ S, k1.X S 0 = k1.E (S + 1)) → (∀ S, k2.X S 0 = k2.E (S + 1)) →
        (¬ Function.Surjective (k1.lam + k2.lam) → W π1 π2) →
        ∀ (a : K) (δ : Fin l → K),
          (a + k1.lam δ ≠ 0 ∨ (k1.lam + k2.lam) δ ≠ 0) →
          collProb (gC k1 k2) (a, δ) < (2 * 128 + 2 * 128 ^ 2 : ℝ) / 2 ^ 128 ∧
          collProb (gC k1 k2) (a, δ) < 1 / 2 ^ 112 := by
  constructor
  · -- probability of the failure set
    set P := Fintype.card (Equiv.Perm K) with hPdef
    have hP : 0 < P := Fintype.card_pos
    set a := (univ.filter (fun π : Equiv.Perm K => 2 * 128 ≤ deltaMax π)).card with ha
    set c := (univ.filter (fun π : Equiv.Perm K => 128 ≤ phiMax π)).card with hc
    set w := (univ.filter (fun p : Equiv.Perm K × Equiv.Perm K => W p.1 p.2)).card with hw
    have ha' : a * 2 ^ 460 < P := delta_tail_128 hcard h6
    have hc' : c * 2 ^ 460 < P := phi_tail_128 h6'
    have hsub : badC W ⊆
        ((univ.filter (fun π : Equiv.Perm K => 2 * 128 ≤ deltaMax π)) ×ˢ
            (univ : Finset (Equiv.Perm K))) ∪
          (((univ : Finset (Equiv.Perm K)) ×ˢ
              (univ.filter (fun π : Equiv.Perm K => 2 * 128 ≤ deltaMax π))) ∪
            (((univ : Finset (Equiv.Perm K)) ×ˢ
                (univ.filter (fun π : Equiv.Perm K => 128 ≤ phiMax π))) ∪
              univ.filter (fun p : Equiv.Perm K × Equiv.Perm K => W p.1 p.2))) := by
      intro p hp
      simp only [badC, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
        true_and, and_true]
      tauto
    have hcardB : (badC W).card ≤ a * P + (P * a + (P * c + w)) := by
      refine le_trans (Finset.card_le_card hsub) ?_
      refine le_trans (Finset.card_union_le _ _) ?_
      refine Nat.add_le_add (by rw [Finset.card_product]; simp [hPdef, ha]) ?_
      refine le_trans (Finset.card_union_le _ _) ?_
      refine Nat.add_le_add (by rw [Finset.card_product]; simp [hPdef, ha]) ?_
      refine le_trans (Finset.card_union_le _ _) ?_
      exact Nat.add_le_add (by rw [Finset.card_product]; simp [hPdef, hc]) le_rfl
    have hPP : Fintype.card (Equiv.Perm K × Equiv.Perm K) = P * P := Fintype.card_prod _ _
    rw [hPP] at hW ⊢
    -- real arithmetic
    have hPr : (0 : ℝ) < P := by exact_mod_cast hP
    have ha'' : (a : ℝ) * 2 ^ 460 < P := by exact_mod_cast ha'
    have hc'' : (c : ℝ) * 2 ^ 460 < P := by exact_mod_cast hc'
    have hW' : (w : ℝ) * 2 ^ 256 ≤ (2 ^ 128 + 1) * (P * P) := by exact_mod_cast hW
    have hB : ((badC W).card : ℝ) ≤ a * P + (P * a + (P * c + w)) := by exact_mod_cast hcardB
    have hgoal : ((badC W).card : ℝ) * 2 ^ 127 < (P : ℝ) * (P : ℝ) := by
      have e1 : (a : ℝ) * P ≤ P * P / 2 ^ 460 := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have e2 : (c : ℝ) * P ≤ P * P / 2 ^ 460 := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have e3 : (w : ℝ) ≤ (2 ^ 128 + 1) * (P * P) / 2 ^ 256 := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have hPP0 : (0 : ℝ) < P * P := by positivity
      have : ((badC W).card : ℝ) ≤ (3 / 2 ^ 460 + (2 ^ 128 + 1) / 2 ^ 256) * (P * P) := by
        have : (a : ℝ) * P + (P * a + (P * c + w)) ≤
            P * P / 2 ^ 460 + (P * P / 2 ^ 460 + (P * P / 2 ^ 460 +
              (2 ^ 128 + 1) * (P * P) / 2 ^ 256)) := by
          have : (P : ℝ) * a = a * P := mul_comm _ _
          have : (P : ℝ) * c = c * P := mul_comm _ _
          linarith
        refine le_trans hB (le_trans this (le_of_eq ?_))
        ring
      have hr : ((3 : ℝ) / 2 ^ 460 + (2 ^ 128 + 1) / 2 ^ 256) * 2 ^ 127 < 1 := by norm_num
      have h127 : ((badC W).card : ℝ) * 2 ^ 127 ≤
          ((3 / 2 ^ 460 + (2 ^ 128 + 1) / 2 ^ 256) * ((P : ℝ) * P)) * 2 ^ 127 :=
        mul_le_mul_of_nonneg_right this (by positivity)
      have h3 : ((3 / 2 ^ 460 + (2 ^ 128 + 1) / 2 ^ 256) * ((P : ℝ) * P)) * 2 ^ 127 =
          ((3 / 2 ^ 460 + (2 ^ 128 + 1) / 2 ^ 256) * 2 ^ 127) * ((P : ℝ) * P) := by ring
      have h4 := mul_lt_mul_of_pos_right hr hPP0
      linarith
    exact_mod_cast hgoal
  · intro π1 π2 k1 k2 h1 h2 hnb hX1 hX2 hcov a δ huw
    simp only [badC, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_le] at hnb
    obtain ⟨hd1, hd2, hf2, hnW⟩ := hnb
    have hΛ : Function.Surjective (k1.lam + k2.lam) := by
      by_contra hn; exact hnW (hcov hn)
    have hE1 : Function.Injective k1.E := h1 ▸ π1.injective
    have hE2 : Function.Injective k2.E := h2 ▸ π2.injective
    have hp := prop8_prob k1 k2 hE1 hE2 hX1 hX2 hΛ a δ huw
    rw [← h1, ← h2] at hp
    have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
    have hc : (Fintype.card K : ℝ) = 2 ^ 128 := by exact_mod_cast hcard
    have hnum : (deltaMax (⇑π1) : ℝ) + phiMax (⇑π2) * deltaMax (⇑π2) ≤ 32640 := by
      have a1 : deltaMax (⇑π1) ≤ 255 := by omega
      have a2 : deltaMax (⇑π2) ≤ 255 := by omega
      have a3 : phiMax (⇑π2) ≤ 127 := by omega
      have : deltaMax (⇑π1) + phiMax (⇑π2) * deltaMax (⇑π2) ≤ 255 + 127 * 255 :=
        Nat.add_le_add a1 (Nat.mul_le_mul a3 a2)
      exact_mod_cast this
    have hp2 : collProb (gC k1 k2) (a, δ) ≤ 32640 / 2 ^ 128 := by
      refine le_trans hp ?_
      rw [hc]; gcongr
    constructor
    · exact lt_of_le_of_lt hp2 (by norm_num)
    · exact lt_of_le_of_lt hp2 (by norm_num)

end Numbers

/-! ## Non-vacuity -/

section Content
open SimonHCTR

theorem collProb_zero {X R : Type*} [AddCommGroup X] [Fintype X] [DecidableEq R] (g : X → R) :
    collProb g 0 = 1 := by
  unfold collProb
  have : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  simp [this.ne']

/-- The ring `(Z/2)^3` of three-bit blocks, of characteristic two. -/
abbrev K3 := ZMod 2 × ZMod 2 × ZMod 2

def toN (x : K3) : ℕ := 4 * x.1.val + 2 * x.2.1.val + x.2.2.val

def ofN (n : ℕ) : K3 := ((n / 4 : ℕ), ((n / 2 % 2 : ℕ), (n % 2 : ℕ)))

/-- A permutation of `(Z/2)^3` with `Δ = 2` and `Φ = 2`: the table `0,1,3,4,6,2,7,5`. -/
def E3 (x : K3) : K3 := ofN ([0, 1, 3, 4, 6, 2, 7, 5].getD (toN x) 0)

theorem E3_injective : Function.Injective E3 := by decide +kernel

theorem deltaMax_E3 : deltaMax E3 = 2 := by decide +kernel

theorem phiMax_E3 : phiMax E3 = 2 := by decide +kernel

theorem card_K3 : Fintype.card K3 = 8 := by
  simp [Fintype.card_prod, ZMod.card]

/-- A toy key over `K3` with one tail block, `E = E3`, and keystream `X S = (E3 (S + 1))`. -/
def key3 (lam : (Fin 1 → K3) →+ K3) : HCTR2Key K3 1 where
  E := E3
  Einv := E3
  L := 0
  X := fun S _ => E3 (S + 1)
  c := 0
  lam := lam

def lamEval : (Fin 1 → K3) →+ K3 := Pi.evalAddMonoidHom (fun _ => K3) 0

theorem key3_X : ∀ lam S, (key3 lam).X S 0 = (key3 lam).E (S + 1) := fun _ _ => rfl

/-- Content of Proposition 7: the hypotheses hold for an explicit instance, the bound is
`1/4` there, and the bound fails for the zero shift, which lies in `S`. -/
theorem prop7_content :
    Function.Injective (fun S => (key3 lamEval).X S 0) ∧
      (∃ (a : K3) (δ : Fin 1 → K3), a + lamEval δ ≠ 0 ∧
        collProb (gp (key3 lamEval)) (a, δ) ≤ (deltaMax E3 : ℝ) / Fintype.card K3) ∧
      (deltaMax E3 : ℝ) / Fintype.card K3 < collProb (gp (key3 lamEval)) (0, 0) := by
  have hX : Function.Injective (fun S => (key3 lamEval).X S 0) := by
    intro S S' h
    exact add_right_cancel (E3_injective h)
  refine ⟨hX, ⟨(1, 0, 0), 0, ?_, ?_⟩, ?_⟩
  · simp [lamEval]
  · exact prop7_prob (key3 lamEval) hX _ _ (by simp [lamEval])
  · have h1 : collProb (gp (key3 lamEval)) ((0 : K3), (0 : Fin 1 → K3)) = 1 :=
      collProb_zero _
    rw [h1, deltaMax_E3, card_K3]; norm_num

/-- Content of Proposition 8: the hypotheses hold for an explicit instance, the bound is
`3/4` there, and the bound fails for the zero shift. -/
theorem prop8_content :
    Function.Surjective ((key3 lamEval).lam + (key3 0).lam) ∧
      (∃ (a : K3) (δ : Fin 1 → K3),
        a + (key3 lamEval).lam δ ≠ 0 ∧
        collProb (gC (key3 lamEval) (key3 0)) (a, δ) ≤
          ((deltaMax E3 : ℝ) + phiMax E3 * deltaMax E3) / Fintype.card K3) ∧
      ((deltaMax E3 : ℝ) + phiMax E3 * deltaMax E3) / Fintype.card K3 <
        collProb (gC (key3 lamEval) (key3 0)) (0, 0) := by
  have hΛ : Function.Surjective ((key3 lamEval).lam + (key3 0).lam) := by
    intro y
    exact ⟨fun _ => y, by simp [key3, lamEval]⟩
  refine ⟨hΛ, ⟨(1, 0, 0), 0, ?_, ?_⟩, ?_⟩
  · simp [key3, lamEval]
  · exact prop8_prob (key3 lamEval) (key3 0) E3_injective E3_injective (key3_X _) (key3_X _)
      hΛ _ _ (Or.inl (by simp [key3, lamEval]))
  · have h1 : collProb (gC (key3 lamEval) (key3 0)) ((0 : K3), (0 : Fin 1 → K3)) = 1 :=
      collProb_zero _
    rw [h1, deltaMax_E3, phiMax_E3, card_K3]; norm_num

/-- The block size `n = 128`: a finite field of characteristic `2` with `2^128` elements. -/
theorem field128_content :
    Nat.card (GaloisField 2 128) = 2 ^ 128 ∧ CharP (GaloisField 2 128) 2 :=
  ⟨GaloisField.card 2 128 (by norm_num), inferInstance⟩

/-- The two statements of Lemma 6 hold for the block size `n = 1` (`K = Z/2`). -/
theorem lemma6_content : Lemma6Delta (ZMod 2) 1 ∧ Lemma6Phi (ZMod 2) 1 := by
  have hc : Fintype.card (Equiv.Perm (ZMod 2)) = 2 := by
    rw [Fintype.card_perm]; simp [ZMod.card]
  constructor
  · intro m hm hm2
    have : m = 1 := by
      have : (2 : ℕ) ^ (1 - 2) = 1 := by norm_num
      omega
    subst this
    simp only [Nat.factorial_one, mul_one, hc]
    refine le_trans (Finset.card_filter_le _ _) ?_
    rw [Finset.card_univ, hc]; norm_num
  · intro m hm hm2
    have : m = 1 := by
      have : (2 : ℕ) ^ (1 - 2) = 1 := by norm_num
      omega
    subst this
    simp only [Nat.factorial_one, mul_one, hc]
    refine le_trans (Finset.card_filter_le _ _) ?_
    rw [Finset.card_univ, hc]; norm_num

/-- The event `W = ∅` meets the size condition of Proposition 8 trivially. -/
theorem W_content (K : Type*) [Fintype K] [DecidableEq K] :
    (Finset.univ.filter (fun p : Equiv.Perm K × Equiv.Perm K =>
      (fun _ _ => False : Equiv.Perm K → Equiv.Perm K → Prop) p.1 p.2)).card * 2 ^ 256 ≤
      (2 ^ 128 + 1) * Fintype.card (Equiv.Perm K × Equiv.Perm K) := by
  simp

end Content

#print axioms prop7_prob
#print axioms prop7
#print axioms prop8_prob
#print axioms prop8
#print axioms prop7_content
#print axioms prop8_content

end HctrC
