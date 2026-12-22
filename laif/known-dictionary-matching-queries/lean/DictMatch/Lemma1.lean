import DictMatch.Defs

/-!
# Lemma 1 of the README, both directions

`period_between` is the step from the definitions of `λ` and `ρ` to the period of the text on `[a, c)`.
`lemma1` is Lemma 1: `y` occurs at `t = s - δ` iff the left and right conditions hold.
-/

namespace DictMatch

open KnownPattern

variable {α : Type*}

/-- The left end `a = max (λ + 1) (s - m)` of the periodic stretch of the text. -/
def leftEnd (lam : Option ℕ) (s m : ℕ) : ℕ :=
  match lam with
  | none => s - m
  | some l => max (l + 1) (s - m)

/-- The right end `c = min ρ n (s + L + m)` of the periodic stretch of the text. -/
def rightEnd (rho : Option ℕ) (n s L m : ℕ) : ℕ :=
  match rho with
  | none => min n (s + L + m)
  | some p => min p (min n (s + L + m))

/-- From the definitions of `λ` and `ρ`: the text has period `q` on `[a, c)`. -/
theorem period_between {x : ℕ → α} {q s L m n : ℕ} {lam rho : Option ℕ}
    (hqL : q ≤ L) (hxM : HasPeriod x s (s + L) q) (hlam : IsLam x q s m lam)
    (hrho : IsRho x q s L m n rho) :
    HasPeriod x (leftEnd lam s m) (rightEnd rho n s L m) q := by
  intro k ha hk
  by_cases hks : k < s
  · have hnb : ¬ Break x q k := by
      cases lam with
      | none => exact hlam k (by simp [leftEnd] at ha; omega) hks
      | some l =>
        simp only [leftEnd] at ha
        exact hlam.2.2.2 k (by omega) hks
    exact not_not.1 hnb
  · by_cases hkq : k + q < s + L
    · exact hxM k (by omega) hkq
    · have hj : x (k + q) = x (k + q - q) := by
        cases rho with
        | none =>
          simp only [rightEnd] at hk
          exact hrho (k + q) (by omega) (by omega) (by omega)
        | some p =>
          simp only [rightEnd] at hk
          exact hrho.2.2.2.2 (k + q) (by omega) (by omega)
      have : k + q - q = k := by omega
      rw [this] at hj
      exact hj.symm

/-- **Lemma 1.** `t = s - δ`, the window of `y` at `δ` equals the common part, `[ℓ, r)` is the maximal run of `y`
containing the windows. Then `y` occurs at `t` iff the left and right conditions hold. -/
theorem lemma1 {x y : ℕ → α} {n m s L w t δ q ℓ r : ℕ} {lam rho : Option ℕ}
    (hLw : L + w = m + 1) (hL : 1 ≤ L) (hδ : δ < w) (ht : t + δ = s) (htn : t + m ≤ n)
    (hq0 : 0 < q) (hqL : q ≤ L) (hxM : HasPeriod x s (s + L) q)
    (hwin : ∀ k < L, x (s + k) = y (δ + k))
    (hrun : IsMaxRun y q m δ (δ + L) ℓ r)
    (hlam : IsLam x q s m lam) (hrho : IsRho x q s L m n rho) :
    OccAt x y m t ↔ LeftOK x y lam t ℓ ∧ RightOK x y rho t r m := by
  obtain ⟨hℓδ, hδr, hrm, hper, hlb, hrb⟩ := hrun
  constructor
  · intro hocc
    have hcopy : HasPeriod x (t + ℓ) (t + r) q := run_copied hocc hper hrm
    refine ⟨?_, ?_⟩
    · by_cases hℓ : 0 < ℓ
      · left
        have hb : x (t + (ℓ - 1)) ≠ x (t + (ℓ - 1) + q) :=
          left_break hocc (hlb hℓ) (by
            have : ℓ + q ≤ r := by
              have := hδr
              omega
            omega)
        have e : t + ℓ - 1 = t + (ℓ - 1) := by omega
        refine ⟨hℓ, ?_, fun k hk => hocc k (by omega)⟩
        cases lam with
        | none =>
          exfalso
          exact hlam (t + (ℓ - 1)) (by omega) (by omega) hb
        | some l =>
          obtain ⟨hb', hl1, hl2, hl3⟩ := hlam
          have h1 : t + (ℓ - 1) ≤ l := by
            by_contra hcon
            exact hl3 (t + (ℓ - 1)) (by omega) (by omega) hb
          have h2 : l ≤ t + (ℓ - 1) := by
            by_contra hcon
            apply hb'
            exact hcopy l (by omega) (by omega)
          rw [e]; congr 1; omega
      · right
        have hℓ0 : ℓ = 0 := by omega
        refine ⟨hℓ0, ?_⟩
        cases lam with
        | none => left; rfl
        | some l =>
          right
          refine ⟨l, rfl, ?_⟩
          obtain ⟨hb', hl1, hl2, hl3⟩ := hlam
          by_contra hcon
          apply hb'
          exact hcopy l (by omega) (by omega)
    · by_cases hr : r < m
      · left
        have hb : x (t + (r - q)) ≠ x (t + r) := by
          have h1 : r - q + q = r := by omega
          have := left_break hocc (l := r - q) (q := q) (by rw [h1]; exact hrb hr) (by omega)
          have h3 : t + (r - q) + q = t + r := by omega
          rwa [h3] at this
        refine ⟨hr, ?_, fun k h1 h2 => hocc k h2⟩
        have hs : s + L ≤ t + r := by omega
        cases rho with
        | none =>
          exfalso
          apply hb
          have := hrho (t + r) hs (by omega) (by omega)
          have h3 : t + r - q = t + (r - q) := by omega
          rw [h3] at this
          exact this.symm
        | some p =>
          obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := hrho
          have h1 : p ≤ t + r := by
            by_contra hcon
            apply hb
            have := hp5 (t + r) hs (by omega)
            have h3 : t + r - q = t + (r - q) := by omega
            rw [h3] at this
            exact this.symm
          have h2 : t + r ≤ p := by
            by_contra hcon
            apply hp4
            have := hcopy (p - q) (by omega) (by omega)
            have h3 : p - q + q = p := by omega
            rw [h3] at this
            exact this.symm
          congr 1; omega
      · right
        have hrm' : r = m := by omega
        refine ⟨hrm', ?_⟩
        cases rho with
        | none => left; rfl
        | some p =>
          right
          refine ⟨p, rfl, ?_⟩
          by_contra hcon
          apply hrho.2.2.2.1
          have := hcopy (p - q) (by have := hrho.1; omega) (by have := hrho.1; omega)
          have h3 : p - q + q = p := by have := hrho.1; omega
          rw [h3] at this
          exact this.symm
  · rintro ⟨hl, hr⟩
    have hp := period_between hqL hxM hlam hrho
    have hwin' : ∀ k < L, x (t + (δ + k)) = y (δ + k) := by
      intro k hk
      have := hwin k hk
      have h1 : t + (δ + k) = s + k := by omega
      rw [h1]; exact this
    have hleft : ∀ k < ℓ, x (t + k) = y k := by
      rcases hl with ⟨_, _, h⟩ | ⟨h0, _⟩
      · exact h
      · intro k hk; omega
    have hright : ∀ k, r ≤ k → k < m → x (t + k) = y k := by
      rcases hr with ⟨_, _, h⟩ | ⟨h0, _⟩
      · exact h
      · intro k h1 h2; omega
    have ha : leftEnd lam s m ≤ t + ℓ := by
      rcases hl with ⟨hℓ, hlm, _⟩ | ⟨hℓ0, hl'⟩
      · subst hlm; simp only [leftEnd]; omega
      · rcases hl' with h | ⟨l, hl1, hl2⟩
        · subst h; simp only [leftEnd]; omega
        · subst hl1; simp only [leftEnd]; omega
    have hc : t + r ≤ rightEnd rho n s L m := by
      rcases hr with ⟨hr1, hrm', _⟩ | ⟨hr1, hr'⟩
      · subst hrm'; simp only [rightEnd]; omega
      · rcases hr' with h | ⟨p, hp1, hp2⟩
        · subst h; simp only [rightEnd]; omega
        · subst hp1; simp only [rightEnd]; omega
    exact occ_of_parts hq0 hp hper hwin' hℓδ hδr hqL ha hc hleft hright

end DictMatch
