import Dual.LinCombine
import Dual.LinSmooth
import Dual.LinAverage
import Dual.LinSegment
import Dual.LinDiscretize

/-! Linearization of a metric embedding into the specified real L¹ space. -/
noncomputable section
namespace DualExt

theorem linearization (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] : Linearization X :=
  linearization_of_inputs X (linSmooth (StrongDual ℝ X))
    (linAverage (StrongDual ℝ X) (linSegment (StrongDual ℝ X))) linDiscretize

end DualExt

