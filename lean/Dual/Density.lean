import Dual.Basic

noncomputable section
open MeasureTheory
namespace DualExt

structure Density (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] (μ : Measure X) (K : ℝ) where
  p : X → ℝ
  cont : Continuous p
  nonneg : ∀ u, 0 ≤ p u
  supp : ∀ u, p u ≠ 0 → ‖u‖ ≤ 2
  mass : (∫ u, p u ∂μ) = 1
  shift : ∀ v : X, (∫ u, |p (u - v) - p u| ∂μ) ≤ K * ‖v‖

end DualExt
