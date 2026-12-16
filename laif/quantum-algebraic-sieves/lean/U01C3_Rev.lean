import Mathlib

/-!
# Segment reversal on positions

For `p ≤ q < k` the map `rho p q` reverses the positions `p, ..., q` and the map `sig p q`
reverses the steps `p, ..., q - 1`. Both are involutions of `Fin k`.
-/

namespace U01C3

/-- Reversal of the positions `p, ..., q`. -/
def rho (p q i : ℕ) : ℕ := if p ≤ i ∧ i ≤ q then p + q - i else i

/-- Reversal of the steps `p, ..., q - 1`. -/
def sig (p q i : ℕ) : ℕ := if p ≤ i ∧ i < q then p + q - 1 - i else i

theorem rho_lt {p q k : ℕ} (hq : q < k) {i : ℕ} (hi : i < k) : rho p q i < k := by
  unfold rho; split_ifs <;> omega

theorem sig_lt {p q k : ℕ} (hq : q < k) {i : ℕ} (hi : i < k) : sig p q i < k := by
  unfold sig; split_ifs <;> omega

theorem rho_inv (p q i : ℕ) (h : p ≤ q) : rho p q (rho p q i) = i := by
  unfold rho; split_ifs <;> omega

theorem sig_inv (p q i : ℕ) (h : p ≤ q) : sig p q (sig p q i) = i := by
  unfold sig; split_ifs <;> omega

/-- The reversal of positions as a permutation of `Fin k`. -/
def rhoF {k : ℕ} (p q : ℕ) (hpq : p ≤ q) (hq : q < k) : Equiv.Perm (Fin k) where
  toFun i := ⟨rho p q i, rho_lt hq i.2⟩
  invFun i := ⟨rho p q i, rho_lt hq i.2⟩
  left_inv i := Fin.ext (rho_inv p q i hpq)
  right_inv i := Fin.ext (rho_inv p q i hpq)

/-- The reversal of steps as a permutation of `Fin k`. -/
def sigF {k : ℕ} (p q : ℕ) (hpq : p ≤ q) (hq : q < k) : Equiv.Perm (Fin k) where
  toFun i := ⟨sig p q i, sig_lt hq i.2⟩
  invFun i := ⟨sig p q i, sig_lt hq i.2⟩
  left_inv i := Fin.ext (sig_inv p q i hpq)
  right_inv i := Fin.ext (sig_inv p q i hpq)

@[simp] theorem rhoF_val {k p q : ℕ} (hpq : p ≤ q) (hq : q < k) (i : Fin k) :
    (rhoF p q hpq hq i).val = rho p q i := rfl

@[simp] theorem sigF_val {k p q : ℕ} (hpq : p ≤ q) (hq : q < k) (i : Fin k) :
    (sigF p q hpq hq i).val = sig p q i := rfl

theorem rhoF_rhoF {k p q : ℕ} (hpq : p ≤ q) (hq : q < k) (i : Fin k) :
    rhoF p q hpq hq (rhoF p q hpq hq i) = i := Fin.ext (rho_inv p q i hpq)

theorem sigF_sigF {k p q : ℕ} (hpq : p ≤ q) (hq : q < k) (i : Fin k) :
    sigF p q hpq hq (sigF p q hpq hq i) = i := Fin.ext (sig_inv p q i hpq)

end U01C3
