import Mathlib

/-- Equality at every shared positive multiplier forces the two positive inputs to agree. -/
def pongsriiam_quasi_injective {α : Type} (f : ℕ → α) : Prop :=
  ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
    (∀ n : ℕ, 1 ≤ n → f (a * n) = f (b * n)) → a = b

/-- The composition question in Pongsriiam's Question 19. -/
def wishpool_target_prop : Prop :=
  ∀ (f : ℕ → ℂ) (g : ℕ → ℕ),
    (∀ n : ℕ, 1 ≤ n → 1 ≤ g n) →
    pongsriiam_quasi_injective f → pongsriiam_quasi_injective g →
    pongsriiam_quasi_injective (f ∘ g)
