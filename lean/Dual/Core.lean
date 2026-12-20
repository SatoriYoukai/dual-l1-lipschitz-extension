import Dual.Selector
import Dual.Convolution
import Dual.Glue
import Dual.Models

/-! Convert the translation estimate of a probability density to an admissible
extension constant. Scales are halved since the support lies in the ball of radius two. -/

noncomputable section
open MeasureTheory
namespace DualExt
universe u v

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]

theorem density_extension {K : ℝ} (hK : 1 ≤ K) (k : Density X μ K) :
    2000 * K ∈ extensionCosts.{u,v} X := by
  rw [show 2000 * K = 1000 * (K * 2) by ring]
  refine ⟨by linarith only [hK], ?_⟩
  intro Z _ _ _ A f hf
  rcases A.eq_empty_or_nonempty with hA | ha
  · subst A
    refine ⟨fun _ => 0, Set.eqOn_empty _ _, ?_⟩
    intro x y
    rw [dist_self]
    exact mul_nonneg (by linarith only [hK]) dist_nonneg
  obtain ⟨n⟩ := hasNear ha hf
  obtain ⟨s⟩ := hasSmooth ha n hK k
  exact glue ha n (by linarith only [hK]) s

theorem density_modulus {K : ℝ} (hK : 1 ≤ K) (k : Density X μ K) :
    modulus.{u,v} X ≤ 2000 * K :=
  csInf_le (extensionCosts_bddBelow X) (density_extension hK k)

end DualExt
