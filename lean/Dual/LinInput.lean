import Dual.Polar
import Dual.Definitions

noncomputable section
namespace DualExt

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Finite linearization at distortion at most twice the given metric distortion. -/
def Linearization : Prop :=
  ∀ D ∈ distortions X, ∃ (N : ℕ) (L : StrongDual ℝ X →ₗ[ℝ] Cube N),
    ∀ φ, ‖φ‖ ≤ cost (L φ) ∧ cost (L φ) ≤ 2 * D * ‖φ‖

end DualExt
