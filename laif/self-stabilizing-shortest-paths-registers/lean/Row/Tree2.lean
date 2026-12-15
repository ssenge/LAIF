import Mathlib
import Row.Tree
import Row.Dist

/-!
# Distances in the instance of the shortest-path-tree theorem

A potential `phi2` that is `1`-Lipschitz gives the lower bounds; explicit walks give the upper bounds. After update `i`,
with `m = M i j`: `d(x_j) = Y + 4 - m` for `x_j = c_{j,ℓ}`, `d(c_{j,ℓ-1}) = Y + 4 - 2m`, `d(t_ℓ) = Y + 3`.
-/

namespace Row
namespace V
variable {N p h m : ℕ}

/-- The potential after the update of row `i`. -/
def phi2 (h : ℕ) (M : Fin N → Fin p → Fin (2 ^ 1)) (i : Fin N) : V N p h m → ℕ
  | .s => 0
  | .v i' => if i = i' then 1 else 5
  | .a j => 5 - 2 * (M i j : ℕ)
  | .c j k => if k.val = 2 ^ h - 1 then 2 ^ h + 4 - (M i j : ℕ) else 6 - 2 * (M i j : ℕ) + k.val
  | .t _ _ => 2 ^ h + 3
  | .pd _ => 1

theorem phi2_lip (hh : 2 ≤ h) (M : Fin N → Fin p → Fin (2 ^ 1)) (i : Fin N) {a b : V N p h m} {c : ℕ}
    (hw : wV2 M (some i) a b = some c) : phi2 h M i b ≤ phi2 h M i a + c := by
  have hM : ∀ i j, (M i j : ℕ) < 2 := fun i j => by simpa using (M i j).2
  have hY : 4 ≤ 2 ^ h := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh
  rcases a with _ | i' | j | ⟨j, k⟩ | ⟨d, r⟩ | q <;> rcases b with _ | i'' | j' | ⟨j', k'⟩ | ⟨d', r'⟩ | q' <;>
    simp [wV2, phi2] at hw ⊢ <;>
    (try have h1 := hM i j) <;> (try have h2 := hM i' j) <;> (try have h3 := hM i'' j) <;>
    (try have h4 := hM i' j') <;> (try have h5 := hM i'' j') <;> (try have h6 := hM i j') <;>
    (try have h7 := k.2) <;> (try have h8 := k'.2) <;>
    (first | subst hw | (obtain ⟨⟨hj, hk⟩, rfl⟩ := hw; try subst hj) | (obtain ⟨_, rfl⟩ := hw) | skip) <;>
    (try split_ifs) <;> (try subst_vars) <;> (try simp only [Hw3] at *) <;> (try simp only [Fin.val_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod] at *) <;> (first | omega | (trace_state; omega))

variable {n : ℕ} (e : V N p h m ≃ Fin n) (M : Fin N → Fin p → Fin (2 ^ 1))

/-- The network on `Fin n` obtained from the new instance by a relabelling. -/
def mkNet2 (e : V N p h m ≃ Fin n) (M : Fin N → Fin p → Fin (2 ^ 1)) (o : Option (Fin N)) : Net n :=
  ⟨fun u v => wV2 M o (e.symm u) (e.symm v), e .s, fun u v => wV2_symm M o _ _⟩

theorem mkNet2_w (o : Option (Fin N)) (a b : V N p h m) : (mkNet2 e M o).w (e a) (e b) = wV2 M o a b := by
  simp [mkNet2]

theorem reach_path2 (hh : 1 ≤ h) (i : Fin N) (j : Fin p) :
    ∀ k (hk : k < 2 ^ h), Reach (mkNet2 e M (some i)) (e (.c j ⟨k, hk⟩)) (6 - 2 * (M i j : ℕ) + k) := by
  have hM : (M i j : ℕ) < 2 := by simpa using (M i j).2
  intro k
  induction k with
  | zero =>
    intro hk
    have r0 : Reach (mkNet2 e M (some i)) (e .s) 0 := Reach.start
    have r1 := r0.step (v := e (.v i)) (c := 1) (by rw [mkNet2_w]; simp [wV2])
    have r2 := r1.step (v := e (.a j)) (c := 4 - 2 * (M i j : ℕ)) (by rw [mkNet2_w]; simp [wV2])
    have r3 := r2.step (v := e (.c j ⟨0, hk⟩)) (c := 1) (by rw [mkNet2_w]; simp [wV2])
    have : 0 + 1 + (4 - 2 * (M i j : ℕ)) + 1 = 6 - 2 * (M i j : ℕ) + 0 := by omega
    rw [this] at r3
    exact r3
  | succ k ih =>
    intro hk
    have r := (ih (by omega)).step (v := e (.c j ⟨k + 1, hk⟩)) (c := 1) (by rw [mkNet2_w]; simp [wV2])
    have : 6 - 2 * (M i j : ℕ) + k + 1 = 6 - 2 * (M i j : ℕ) + (k + 1) := by omega
    rw [this] at r
    exact r

theorem reach_t (hh : 1 ≤ h) (o : Option (Fin N)) :
    Reach (mkNet2 e M o) (e (.t ⟨h, by omega⟩ ⟨2 ^ h - 1, by show 2 ^ h - 1 < 2 ^ h; have := Nat.one_le_two_pow (n := h); omega⟩))
      (2 ^ h + 3) := by
  have r0 : Reach (mkNet2 e M o) (e .s) 0 := Reach.start
  have := r0.step (v := e (.t ⟨h, by omega⟩ ⟨2 ^ h - 1, by show 2 ^ h - 1 < 2 ^ h; have := Nat.one_le_two_pow (n := h); omega⟩))
    (c := 2 ^ h + 3) (by rw [mkNet2_w]; simp [wV2])
  simpa using this

theorem reach_x (hh : 1 ≤ h) (o : Option (Fin N)) (j : Fin p) :
    Reach (mkNet2 e M o) (e (.c j ⟨2 ^ h - 1, by have := Nat.one_le_two_pow (n := h); omega⟩)) (2 ^ h + 4) := by
  have hk : 2 ^ h - 1 < 2 ^ h := by have := Nat.one_le_two_pow (n := h); omega
  have := (reach_t e M hh o).step
    (v := e (.c j ⟨2 ^ h - 1, hk⟩)) (c := 1) (by rw [mkNet2_w]; simp [wV2])
  have e1 : 2 ^ h + 3 + 1 = 2 ^ h + 4 := by omega
  rw [e1] at this
  exact this

theorem lower2 (hh : 2 ≤ h) (i : Fin N) {v : V N p h m} {d : ℕ} (hd : Reach (mkNet2 e M (some i)) (e v) d) :
    phi2 h M i v ≤ d := by
  have := reach_lower (mkNet2 e M (some i)) (fun u => phi2 h M i (e.symm u)) (by simp [mkNet2, phi2])
    (fun u v c hc => phi2_lip hh M i hc) hd
  simpa using this

/-- Distance of the last path node `x_j`. -/
theorem dist_x (hh : 2 ≤ h) (i : Fin N) (j : Fin p) {d : ℕ}
    (hd : IsDist (mkNet2 e M (some i))
      (e (.c j ⟨2 ^ h - 1, by have := Nat.one_le_two_pow (n := h); omega⟩)) d) :
    d = 2 ^ h + 4 - (M i j : ℕ) := by
  have hM : (M i j : ℕ) < 2 := by simpa using (M i j).2
  have hk : 2 ^ h - 1 < 2 ^ h := by have := Nat.one_le_two_pow (n := h); omega
  have h1 := lower2 e M hh i hd.1
  simp only [phi2, ite_true] at h1
  have h2 := hd.2 _ (reach_x e M (by omega) (some i) j)
  have h3 := hd.2 _ (reach_path2 e M (by omega) i j (2 ^ h - 1) hk)
  omega

/-- Distance of the last leaf `t_ℓ`. -/
theorem dist_tl (hh : 2 ≤ h) (i : Fin N) {d : ℕ}
    (hd : IsDist (mkNet2 e M (some i))
      (e (.t ⟨h, by omega⟩ ⟨2 ^ h - 1, by show 2 ^ h - 1 < 2 ^ h; have := Nat.one_le_two_pow (n := h); omega⟩)) d) :
    d = 2 ^ h + 3 := by
  have h1 := lower2 e M hh i hd.1
  simp only [phi2] at h1
  have h2 := hd.2 _ (reach_t e M (by omega) (some i))
  omega

/-- Distance of the path node before the last. -/
theorem dist_pre (hh : 2 ≤ h) (i : Fin N) (j : Fin p) {d : ℕ}
    (hd : IsDist (mkNet2 e M (some i))
      (e (.c j ⟨2 ^ h - 2, by have := Nat.one_le_two_pow (n := h); omega⟩)) d) :
    d = 2 ^ h + 4 - 2 * (M i j : ℕ) := by
  have hM : (M i j : ℕ) < 2 := by simpa using (M i j).2
  have hY : 4 ≤ 2 ^ h := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh
  have h1 := lower2 e M hh i hd.1
  simp only [phi2] at h1
  have h2 := hd.2 _ (reach_path2 e M (by omega) i j (2 ^ h - 2) (by omega))
  have e1 : ¬ (2 ^ h - 2 = 2 ^ h - 1) := by omega
  simp only [e1, ite_false] at h1
  omega

theorem wV2_range (hY : (2 ^ h + 6) * (2 ^ h + 6) ≤ n) (o : Option (Fin N)) {a b : V N p h m} {c : ℕ}
    (hw : wV2 M o a b = some c) : 1 ≤ c ∧ c * c ≤ n := by
  have hM : ∀ i j, (M i j : ℕ) < 2 := fun i j => by simpa using (M i j).2
  have h6 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  have key : 1 ≤ c ∧ c ≤ 2 ^ h + 6 := by
    rcases a with _ | i' | j | ⟨j, k⟩ | ⟨d, r⟩ | q <;> rcases b with _ | i'' | j' | ⟨j', k'⟩ | ⟨d', r'⟩ | q' <;>
      simp [wV2] at hw <;>
      (try have h3 := hM i' j') <;> (try have h4 := hM i'' j) <;>
      (first | subst hw | (obtain ⟨_, rfl⟩ := hw) | skip) <;>
      (try split_ifs) <;> (try unfold Hw3 at *) <;> omega
  exact ⟨key.1, (Nat.mul_le_mul key.2 key.2).trans hY⟩

theorem _root_.Row.HopW.edges_mono {X : Type*} {w w' : X → X → Option ℕ} (hw : ∀ x y, (w x y).isSome → (w' x y).isSome)
    {k : ℕ} {u v : X} (h : HopW w k u v) : HopW w' k u v := by
  induction h with
  | refl => exact HopW.refl _
  | step _ ex ih => exact ih.step (hw _ _ ex)
  | stay _ ih => exact ih.stay

theorem hopLe2 (hp : 0 < p) (hN : 0 < N) (o : Option (Fin N)) (D : ℕ) (hD : 2 * h + 9 ≤ D) :
    HopLe (mkNet2 e M o) D := by
  intro u v
  have h0 := ((V.hop_all (L := 1) (M := M) (o := none) hp hN (e.symm u) (e.symm v)).mono D hD)
  have h1 : HopW (wV2 (h := h) (m := m) M o) D (e.symm u) (e.symm v) :=
    h0.edges_mono (fun x y ex => wV2_of_wV M M o ex)
  have := h1.map e
  simp only [Equiv.apply_symm_apply] at this
  exact this.toF

end V
end Row
