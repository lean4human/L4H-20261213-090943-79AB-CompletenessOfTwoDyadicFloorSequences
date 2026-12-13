import Mathlib

def wishpool_target_prop : Prop := (
∀ α β : ℝ, 0 < α → 0 < β → Irrational (α / β) →
    ∃ N : ℤ, ∀ m : ℤ, N ≤ m →
      ∃ F : Finset ℕ, m = Finset.sum F (fun i =>
        if i % 2 = 0 then Int.floor ((2 : ℝ) ^ (i / 2) * α)
        else Int.floor ((2 : ℝ) ^ (i / 2) * β))
)
