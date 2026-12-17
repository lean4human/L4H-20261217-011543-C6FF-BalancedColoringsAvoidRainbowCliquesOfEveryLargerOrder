import Mathlib

/-- Values on the diagonal are unused. Symmetry gives one color per undirected edge. -/
structure E811Coloring (n m : ℕ) where
  color : Fin n → Fin n → Fin m
  symmetric : ∀ v w, color v w = color w v

/-- Every vertex sees the same degree in each color class. -/
def e811Balanced {n m : ℕ} (κ : E811Coloring n m) : Prop :=
  ∀ v c, ((Finset.univ.erase v).filter (fun w => κ.color v w = c)).card = (n - 1) / m

/-- The vertex map is injective, and distinct unordered edges have distinct colors. -/
def e811RainbowCopy {v n m : ℕ} (G : SimpleGraph (Fin v)) (κ : E811Coloring n m) : Prop :=
  ∃ f : Fin v ↪ Fin n, ∀ a b x y : Fin v,
    G.Adj a b → G.Adj x y →
    ¬ ((a = x ∧ b = y) ∨ (a = y ∧ b = x)) →
    κ.color (f a) (f b) ≠ κ.color (f x) (f y)

def wishpool_target_prop : Prop :=
  ∀ q : ℕ, 4 ≤ q →
    let m := q.choose 2
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ Nat.ModEq m n 1 ∧
      ∃ κ : E811Coloring n m, e811Balanced κ ∧
        ¬ e811RainbowCopy (SimpleGraph.completeGraph (Fin q)) κ
