import Dual.Definitions
import Dual.Polar

/-! Interfaces for finite-dimensional linearization. -/
noncomputable section
namespace DualExt

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

def SmoothInput : Prop :=
  ∀ (D s : ℝ), 1 ≤ D → 0 < s →
    ∀ f : E → LOne, (∀ x y, dist (f x) (f y) ≤ D * s * dist x y) →
    ∃ G : E → LOne, ContDiff ℝ 1 G ∧
      (∀ x, dist (G x) (f x) ≤ s / 40) ∧
      ∀ x v, ‖fderiv ℝ G x v‖ ≤ D * s * ‖v‖

def SegmentInput : Prop :=
  ∀ s : ℝ, 0 < s → ∀ G : E → LOne, ContDiff ℝ 1 G →
    ∀ v : E, ‖v‖ = 1 → (∀ x, 19 / 20 * s ≤ dist (G (x + v)) (G x)) →
    ∀ K : Set E, IsCompact K → ∃ n : ℕ, 0 < n ∧ ∃ t : Fin n → ℝ,
      (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ x ∈ K,
      9 / 10 * s * (n : ℝ) ≤ ∑ j, ‖fderiv ℝ G (x + t j • v) v‖

def AverageInput : Prop :=
  ∀ s : ℝ, 0 < s → ∀ G : E → LOne, ContDiff ℝ 1 G →
    ∀ S : Finset E, (∀ v ∈ S, ‖v‖ = 1) →
    (∀ v ∈ S, ∀ x, 19 / 20 * s ≤ dist (G (x + v)) (G x)) →
    ∃ n : ℕ, 0 < n ∧ ∃ y : Fin n → E, ∀ v ∈ S,
      9 / 10 * s * (n : ℝ) ≤ ∑ j, ‖fderiv ℝ G (y j) v‖

def DiscreteInput : Prop :=
  ∀ S : Finset LOne, ∃ (n : ℕ) (P : LOne →ₗ[ℝ] Cube n),
    (∀ u, cost (P u) ≤ ‖u‖) ∧ ∀ u ∈ S, 9 / 10 * ‖u‖ ≤ cost (P u)

end DualExt

