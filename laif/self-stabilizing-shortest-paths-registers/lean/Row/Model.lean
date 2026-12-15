import Mathlib
import Row.Counting

/-!
# The synchronous state model

A network is a symmetric partial weight function on the nodes `Fin n` with a source. A node `v` has the inputs
its identifier `v`, the bit `v = src` and the weights `w v ·` of its incident edges. An algorithm with registers
of at most `S` bits gives, from the inputs of `v`, its own register and the registers of its neighbours (the
function is `none` at non-neighbours), the new register; its output is a function of the register and the
inputs. All nodes move in every round.
-/

namespace Row

structure Net (n : ℕ) where
  w : Fin n → Fin n → Option ℕ
  src : Fin n
  symm : ∀ u v, w u v = w v u

/-- `Reach N v k`: some walk from the source to `v` has total weight `k`. -/
inductive Reach {n : ℕ} (N : Net n) : Fin n → ℕ → Prop
  | start : Reach N N.src 0
  | step {u v : Fin n} {k c : ℕ} : Reach N u k → N.w u v = some c → Reach N v (k + c)

/-- `d` is the shortest-path distance from the source to `v`. -/
def IsDist {n : ℕ} (N : Net n) (v : Fin n) (d : ℕ) : Prop :=
  Reach N v d ∧ ∀ k, Reach N v k → d ≤ k

/-- Admissible instances: weights in `{1, ..., n}`, every node reachable from the source. -/
def Adm1 (n : ℕ) (N : Net n) : Prop :=
  (∀ u v c, N.w u v = some c → 1 ≤ c ∧ c ≤ n) ∧ ∀ v, ∃ d, Reach N v d

structure Alg (n S : ℕ) where
  step : Fin n → Bool → (Fin n → Option ℕ) → BitStr S → (Fin n → Option (BitStr S)) → BitStr S
  out : Fin n → Bool → (Fin n → Option ℕ) → BitStr S → ℕ

abbrev Cfg (n S : ℕ) := Fin n → BitStr S

namespace Alg
variable {n S : ℕ}

def next (A : Alg n S) (N : Net n) (c : Cfg n S) : Cfg n S := fun v =>
  A.step v (decide (v = N.src)) (N.w v) (c v) (fun u => (N.w v u).map (fun _ => c u))

/-- The configuration after `t` synchronous rounds. -/
def run (A : Alg n S) (N : Net n) (c : Cfg n S) : ℕ → Cfg n S
  | 0 => c
  | t + 1 => A.next N (A.run N c t)

def outs (A : Alg n S) (N : Net n) (c : Cfg n S) (v : Fin n) : ℕ :=
  A.out v (decide (v = N.src)) (N.w v) (c v)

/-- A configuration is stabilized: the outputs are good in every round. -/
def Stab (A : Alg n S) (Good : Net n → Fin n → ℕ → Prop) (N : Net n) (c : Cfg n S) : Prop :=
  ∀ t v, Good N v (A.outs N (A.run N c t) v)

/-- Self-stabilization on the admissible instances: from every configuration the outputs become good and
stay good. -/
def SelfStab (A : Alg n S) (Adm : Net n → Prop) (Good : Net n → Fin n → ℕ → Prop) : Prop :=
  ∀ N, Adm N → ∀ c : Cfg n S, ∃ T, ∀ t, T ≤ t → ∀ v, Good N v (A.outs N (A.run N c t) v)

theorem run_add (A : Alg n S) (N : Net n) (c : Cfg n S) (a b : ℕ) :
    A.run N c (a + b) = A.run N (A.run N c a) b := by
  induction b with
  | zero => rfl
  | succ b ih => show A.next N (A.run N c (a + b)) = A.next N (A.run N (A.run N c a) b); rw [ih]

/-- Some self-stabilizing configuration exists: running from any start for the stabilization time. -/
theorem exists_stab (A : Alg n S) {Adm : Net n → Prop} {Good : Net n → Fin n → ℕ → Prop}
    (hA : A.SelfStab Adm Good) (N : Net n) (hN : Adm N) (c0 : Cfg n S) :
    ∃ c, A.Stab Good N c := by
  obtain ⟨T, hT⟩ := hA N hN c0
  refine ⟨A.run N c0 T, fun t v => ?_⟩
  rw [← run_add]
  exact hT (T + t) (by omega) v

/-- One-way simulation. If the sets `B t` shrink, the nodes of `B 0` have the same inputs in `N` and `N'`
and are not the source, every neighbour of a node of `B (t+1)` is in `B t` or is a boundary node `bnd t r`,
the starting registers agree on `B 0` and the boundary registers agree in every round `t < T`, then the
registers agree on `B t` after `t` rounds for every `t ≤ T`. -/
theorem sim (A : Alg n S) (N N' : Net n) (c c' : Cfg n S) {h : ℕ} (B : ℕ → Finset (Fin n))
    (bnd : ℕ → Fin h → Option (Fin n)) (wP : Fin n → Fin n → Option ℕ) (T : ℕ)
    (hmono : ∀ t, B (t + 1) ⊆ B t)
    (hw : ∀ v ∈ B 0, N.w v = wP v ∧ N'.w v = wP v)
    (hsrc : ∀ v ∈ B 0, v ≠ N.src ∧ v ≠ N'.src)
    (hnb : ∀ t, t < T → ∀ v ∈ B (t + 1), ∀ u, (wP v u).isSome → u ∈ B t ∨ ∃ r, bnd t r = some u)
    (h0 : ∀ v ∈ B 0, c v = c' v)
    (hm : ∀ t, t < T → ∀ r u, bnd t r = some u → A.run N c t u = A.run N' c' t u) :
    ∀ t, t ≤ T → ∀ v ∈ B t, A.run N c t v = A.run N' c' t v := by
  have hanti : Antitone B := antitone_nat_of_succ_le hmono
  intro t
  induction t with
  | zero => intro _ v hv; exact h0 v hv
  | succ t ih =>
    intro htT v hv
    have ih' := ih (by omega)
    have hv0 : v ∈ B 0 := hanti (Nat.zero_le _) hv
    have hvt : v ∈ B t := hmono t hv
    obtain ⟨hw1, hw2⟩ := hw v hv0
    obtain ⟨hs1, hs2⟩ := hsrc v hv0
    show A.step v (decide (v = N.src)) (N.w v) (A.run N c t v)
        (fun u => (N.w v u).map (fun _ => A.run N c t u)) =
      A.step v (decide (v = N'.src)) (N'.w v) (A.run N' c' t v)
        (fun u => (N'.w v u).map (fun _ => A.run N' c' t u))
    rw [decide_eq_false hs1, decide_eq_false hs2, hw1, hw2, ih' v hvt]
    congr 1
    funext u
    cases hwu : wP v u with
    | none => simp
    | some a =>
      have hsome : (wP v u).isSome := by simp [hwu]
      rcases hnb t (by omega) v hv u hsome with hu | ⟨r, hr⟩
      · simp [ih' u hu]
      · simp [hm t (by omega) r u hr]

end Alg
end Row
