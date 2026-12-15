import Mathlib
import Row.Hop

/-!
# Distances in `G(M)` (Lemma 1) and admissibility

A potential `phi` that is `1`-Lipschitz along the edges gives the lower bound on the distance to `c j k`; the path
`s, v_i, a_j, c_{j,0}, ..., c_{j,k}` gives the upper bound.
-/

namespace Row

/-- A feasible potential bounds every walk weight from below. -/
theorem reach_lower {n : ℕ} (N : Net n) (φ : Fin n → ℕ) (hs : φ N.src = 0)
    (hφ : ∀ u v c, N.w u v = some c → φ v ≤ φ u + c) {v : Fin n} {k : ℕ} (h : Reach N v k) : φ v ≤ k := by
  induction h with
  | start => omega
  | @step u v k c _ e ih => have := hφ u v c e; omega

theorem reach_of_hop {n : ℕ} (N : Net n) {k : ℕ} {u v : Fin n} (h : HopW N.w k u v) (hu : u = N.src) :
    ∃ d, Reach N v d := by
  induction h with
  | refl => exact ⟨0, hu ▸ Reach.start⟩
  | step _ e ih =>
    obtain ⟨d, hd⟩ := ih hu
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp e
    exact ⟨d + c, hd.step hc⟩
  | stay _ ih => exact ih hu

namespace V
variable {N p h m : ℕ} {L : ℕ}

/-- The network on `Fin n` obtained from `G(M)` by a relabelling. -/
def mkNet {n : ℕ} (e : V N p h m ≃ Fin n) (L : ℕ) (M : Fin N → Fin p → Fin (2 ^ L)) (o : Option (Fin N)) :
    Net n :=
  ⟨fun u v => wV L M o (e.symm u) (e.symm v), e .s, fun u v => wV_symm L M o _ _⟩

theorem mkNet_w {n : ℕ} (e : V N p h m ≃ Fin n) (M : Fin N → Fin p → Fin (2 ^ L)) (o : Option (Fin N))
    (a b : V N p h m) : (mkNet e L M o).w (e a) (e b) = wV L M o a b := by
  simp [mkNet]

/-- The potential after the update of row `i`. -/
def phi (L : ℕ) (M : Fin N → Fin p → Fin (2 ^ L)) (i : Fin N) : V N p h m → ℕ
  | .s => 0
  | .v i' => if i = i' then 1 else 2 ^ L
  | .a j => 1 + 2 ^ L + M i j
  | .c j k => 2 + 2 ^ L + M i j + k
  | .t _ _ => 2 ^ L + 1
  | .pd _ => 1

theorem phi_lip (M : Fin N → Fin p → Fin (2 ^ L)) (i : Fin N) {a b : V N p h m} {c : ℕ}
    (hw : wV L M (some i) a b = some c) : phi L M i b ≤ phi L M i a + c := by
  have hM : ∀ i j, (M i j : ℕ) + 1 ≤ 2 ^ L := fun i j => (M i j).2
  rcases a with _ | i' | j | ⟨j, k⟩ | ⟨d, r⟩ | q <;> rcases b with _ | i'' | j' | ⟨j', k'⟩ | ⟨d', r'⟩ | q' <;>
    simp [wV, phi] at hw ⊢ <;>
    (try have h1 := hM i j) <;> (try have h2 := hM i' j) <;> (try have h3 := hM i'' j) <;>
    (try have h4 := hM i' j') <;> (try have h5 := hM i'' j') <;> (try have h6 := hM i j') <;>
    (try have h7 := k.2) <;> (try have h8 := k'.2) <;> (try have h9 := Nat.one_le_two_pow (n := h)) <;>
    (first | subst hw | (obtain ⟨⟨hj, hk⟩, rfl⟩ := hw; try subst hj) | (obtain ⟨_, rfl⟩ := hw) | skip) <;>
    (try split_ifs) <;> (try subst_vars) <;> (try simp only [Hw] at *) <;> (try simp only [Fin.val_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod] at *) <;> omega


variable {n : ℕ} (e : V N p h m ≃ Fin n) (M : Fin N → Fin p → Fin (2 ^ L))

theorem reach_path (i : Fin N) (j : Fin p) :
    ∀ k (hk : k < 2 ^ h), Reach (mkNet e L M (some i)) (e (.c j ⟨k, hk⟩)) (2 ^ L + M i j + 2 + k) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have r0 : Reach (mkNet e L M (some i)) (e .s) 0 := Reach.start
    have r1 := r0.step (v := e (.v i)) (c := 1) (by rw [mkNet_w]; simp [wV])
    have r2 := r1.step (v := e (.a j)) (c := 2 ^ L + M i j) (by rw [mkNet_w]; simp [wV])
    have r3 := r2.step (v := e (.c j ⟨0, hk⟩)) (c := 1) (by rw [mkNet_w]; simp [wV])
    have : 0 + 1 + (2 ^ L + (M i j : ℕ)) + 1 = 2 ^ L + M i j + 2 + 0 := by omega
    rw [this] at r3
    exact r3
  | succ k ih =>
    intro hk
    have r := (ih (by omega)).step (v := e (.c j ⟨k + 1, hk⟩)) (c := 1) (by rw [mkNet_w]; simp [wV])
    have : 2 ^ L + (M i j : ℕ) + 2 + k + 1 = 2 ^ L + M i j + 2 + (k + 1) := by omega
    rw [this] at r
    exact r

theorem lower_path (i : Fin N) (j : Fin p) (k : Fin (2 ^ h)) {d : ℕ}
    (hd : Reach (mkNet e L M (some i)) (e (.c j k)) d) : 2 ^ L + (M i j : ℕ) + 2 + (k : ℕ) ≤ d := by
  have := reach_lower (mkNet e L M (some i)) (fun u => phi L M i (e.symm u)) (by simp [mkNet, phi])
    (fun u v c hc => phi_lip M i hc) hd
  simp [phi] at this
  omega

/-- Lemma 1: after update `i` the distance to `c j k` is `W + M i j + 2 + k`. -/
theorem dist_path (i : Fin N) (j : Fin p) (k : Fin (2 ^ h)) {d : ℕ}
    (hd : IsDist (mkNet e L M (some i)) (e (.c j k)) d) : d = 2 ^ L + (M i j : ℕ) + 2 + (k : ℕ) := by
  have h1 := lower_path e M i j k hd.1
  have h2 := hd.2 _ (reach_path e M i j k k.2)
  omega

theorem wV_range (o : Option (Fin N)) (hH : Hw L h ≤ n) (h2 : 2 * 2 ^ L ≤ n) {a b : V N p h m} {c : ℕ}
    (hw : wV L M o a b = some c) : 1 ≤ c ∧ c ≤ n := by
  have hM : ∀ i j, (M i j : ℕ) + 1 ≤ 2 ^ L := fun i j => (M i j).2
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have h6 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  rcases a with _ | i' | j | ⟨j, k⟩ | ⟨d, r⟩ | q <;> rcases b with _ | i'' | j' | ⟨j', k'⟩ | ⟨d', r'⟩ | q' <;>
    simp [wV] at hw <;>
    (try have h3 := hM i' j') <;> (try have h4 := hM i'' j) <;> (try have h5 := k.2) <;>
    (first | subst hw | (obtain ⟨_, rfl⟩ := hw) | skip) <;>
    (try split_ifs) <;> (try unfold Hw at *) <;> omega

theorem hopLe (hp : 0 < p) (hN : 0 < N) (o : Option (Fin N)) (D : ℕ) (hD : 2 * h + 9 ≤ D) :
    HopLe (mkNet e L M o) D := by
  intro u v
  have := ((V.hop_all (L := L) (M := M) (o := o) hp hN (e.symm u) (e.symm v)).mono D hD).map e
  simp only [Equiv.apply_symm_apply] at this
  exact this.toF

theorem adm (hp : 0 < p) (hN : 0 < N) (o : Option (Fin N)) (hH : Hw L h ≤ n) (h2 : 2 * 2 ^ L ≤ n) :
    Adm1 n (mkNet e L M o) := by
  refine ⟨fun u v c hc => wV_range M o hH h2 hc, fun v => ?_⟩
  have := (V.hop_all (L := L) (M := M) (o := o) hp hN .s (e.symm v)).map e
  simp only [Equiv.apply_symm_apply] at this
  exact reach_of_hop (mkNet e L M o) this rfl

end V
end Row
