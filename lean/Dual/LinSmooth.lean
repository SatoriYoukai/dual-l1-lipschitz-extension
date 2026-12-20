import Dual.LinDefs

noncomputable section

open MeasureTheory Metric ContinuousLinearMap
open scoped Convolution NNReal

namespace DualExt

/-- Smoothing with a probability bump preserves the global Lipschitz bound. -/
theorem linSmooth (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : SmoothInput E := by
  intro D s hD hs f hf
  have hD' : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hL : 0 ≤ D * s := mul_nonneg hD'.le hs.le
  let L : ℝ≥0 := ⟨D * s, hL⟩
  have hfLip : LipschitzWith L f := lipschitzWith_iff_dist_le_mul.mpr hf
  borelize E
  let μ : Measure E := .addHaar
  let _ : μ.IsAddHaarMeasure := by dsimp [μ]; infer_instance
  let R : ℝ := 1 / (40 * D)
  have hR : 0 < R := by dsimp [R]; positivity
  let φ : ContDiffBump (0 : E) := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  let G : E → LOne := φ.normed μ ⋆[lsmul ℝ ℝ, μ] f
  have hfloc : LocallyIntegrable f μ := hfLip.continuous.locallyIntegrable
  have hGc : ContDiff ℝ 1 G :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _
      φ.contDiff_normed hfloc
  have hExists (x : E) : Integrable (fun t => φ.normed μ t • f (x - t)) μ := by
    have h := ((φ.hasCompactSupport_normed (μ := μ)).convolutionExists_left
      (lsmul ℝ ℝ : ℝ →L[ℝ] LOne →L[ℝ] LOne) φ.continuous_normed hfloc x).integrable
    simpa only [lsmul_apply] using h
  have hGlip (x y : E) : ‖G x - G y‖ ≤ D * s * ‖x - y‖ := by
    change ‖(∫ t, φ.normed μ t • f (x - t) ∂μ) -
      (∫ t, φ.normed μ t • f (y - t) ∂μ)‖ ≤ _
    rw [← integral_sub (hExists x) (hExists y)]
    calc
      _ ≤ ∫ t, φ.normed μ t * (D * s * ‖x - y‖) ∂μ := by
        apply norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _)
        refine Filter.Eventually.of_forall (fun t => ?_)
        change ‖φ.normed μ t • f (x - t) - φ.normed μ t • f (y - t)‖ ≤
          φ.normed μ t * (D * s * ‖x - y‖)
        rw [← smul_sub, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (φ.nonneg_normed t)]
        apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed t)
        have ht : (x - t) - (y - t) = x - y := by abel
        simpa only [dist_eq_norm, ht] using hf (x - t) (y - t)
      _ = _ := by rw [integral_mul_const, φ.integral_normed, one_mul]
  refine ⟨G, hGc, ?_, ?_⟩
  · intro x
    apply φ.dist_normed_convolution_le hfloc.aestronglyMeasurable
    intro y hy
    calc
      dist (f y) (f x) ≤ D * s * dist y x := hf y x
      _ ≤ D * s * R := mul_le_mul_of_nonneg_left (mem_ball.mp hy).le hL
      _ = s / 40 := by
        dsimp [R]
        field_simp [ne_of_gt hD']
  · intro x v
    have hderiv : ‖fderiv ℝ G x‖ ≤ D * s :=
      norm_fderiv_le_of_lip' ℝ hL (Filter.Eventually.of_forall fun y => hGlip y x)
    exact ((fderiv ℝ G x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hderiv (norm_nonneg _))

end DualExt
