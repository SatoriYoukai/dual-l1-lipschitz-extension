import Dual.Density

noncomputable section

open MeasureTheory Set

namespace DualExt

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [μ.IsAddHaarMeasure]

/-- Integrate the segment estimate, then use Haar invariance in the inner integral. -/
theorem translate_bound (p : X → ℝ) (hp : ContDiff ℝ 1 p)
    (hc : HasCompactSupport p) (v : X) :
    (∫ u, |p (u - v) - p u| ∂μ) ≤ ∫ u, |fderiv ℝ p u v| ∂μ := by
  let d : X → ℝ := fun u => fderiv ℝ p u v
  let q : X → ℝ := fun u => |d u|
  have hd : Continuous d :=
    (hp.continuous_fderiv_apply (by norm_num)).comp
      (continuous_id.prodMk (continuous_const : Continuous (fun _ : X => v)))
  have hq : Integrable q μ :=
    hd.abs.integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) v).abs
  let F : ℝ → X → ℝ := fun t u => q (u - v + t • v)
  have hF : Continuous (Function.uncurry F) := by
    have hline : Continuous (fun z : ℝ × X => z.2 - v + z.1 • v) := by fun_prop
    exact hd.abs.comp hline
  have hn (t : ℝ) (u : X) : 0 ≤ F t u := abs_nonneg _
  have htrans (t : ℝ) : (∫ u, F t u ∂μ) = ∫ u, q u ∂μ := by
    simp only [F, sub_eq_add_neg, add_assoc]
    exact integral_add_right_eq_self q (-v + t • v)
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let _ : IsFiniteMeasure ν := ⟨by
    change volume.restrict (Ioc (0 : ℝ) 1) univ < ⊤
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hInt : Integrable (Function.uncurry F) (ν.prod μ) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · refine Filter.Eventually.of_forall (fun t => ?_)
      simpa only [Function.uncurry_apply_pair, F, sub_eq_add_neg, add_assoc] using
        hq.comp_add_right (-v + t • v)
    · change Integrable (fun t => ∫ u, ‖F t u‖ ∂μ) ν
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (hn _ _), htrans]
      exact integrable_const _
  have hSeg (u : X) : |p (u - v) - p u| ≤ ∫ t : ℝ in (0 : ℝ)..1, F t u := by
    have hderiv (t : ℝ) : HasDerivAt (fun a : ℝ => p (u - v + a • v))
        (d (u - v + t • v)) t := by
      have ha : HasDerivAt (fun a : ℝ => u - v + a • v) v t := by
        simpa only [one_smul] using (((hasDerivAt_id' t).smul_const v).const_add (u - v))
      exact ((hp.differentiable (by norm_num) (u - v + t • v)).hasFDerivAt).comp_hasDerivAt t ha
    have hcont : Continuous (fun t : ℝ => d (u - v + t • v)) := hd.comp (by fun_prop)
    have hFTC : (∫ t : ℝ in (0 : ℝ)..1, d (u - v + t • v)) = p u - p (u - v) := by
      simpa only [one_smul, sub_add_cancel, zero_smul, add_zero] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
          (hcont.intervalIntegrable 0 1)
    calc
      _ = ‖∫ t : ℝ in (0 : ℝ)..1, d (u - v + t • v)‖ := by
        rw [hFTC, Real.norm_eq_abs, abs_sub_comm (p u) (p (u - v))]
      _ ≤ _ := by
        simpa only [F, q, Real.norm_eq_abs] using
          (intervalIntegral.norm_integral_le_integral_norm
            (f := fun t : ℝ => d (u - v + t • v)) (by norm_num : (0 : ℝ) ≤ 1))
  have hSeg' (u : X) : |p (u - v) - p u| ≤ ∫ t, F t u ∂ν := by
    simpa only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), ν] using hSeg u
  have hpInt := hp.continuous.integrable_of_hasCompactSupport (μ := μ) hc
  have hshift : Integrable (fun u => p (u - v)) μ := by
    simpa only [sub_eq_add_neg] using hpInt.comp_add_right (-v)
  change (∫ u, |p (u - v) - p u| ∂μ) ≤ ∫ u, q u ∂μ
  calc
    _ ≤ ∫ u, (∫ t, F t u ∂ν) ∂μ :=
      integral_mono (hshift.sub hpInt).abs hInt.swap.integral_prod_left hSeg'
    _ = ∫ t, (∫ u, F t u ∂μ) ∂ν :=
      (integral_integral_swap hInt).symm
    _ = ∫ u, q u ∂μ := by
      simp_rw [htrans]
      rw [integral_const]
      dsimp only [ν, Measure.real]
      rw [Measure.restrict_apply_univ, Real.volume_Ioc]
      norm_num

/-- A nonnegative compactly supported function with controlled directional derivatives
gives a normalized density with the same directional translation bound. -/
def density_of_derivative {K : ℝ} (p : X → ℝ) (hp : ContDiff ℝ 1 p)
    (hc : HasCompactSupport p) (hn : ∀ u, 0 ≤ p u)
    (hs : ∀ u, p u ≠ 0 → ‖u‖ ≤ 2) (hm : 0 < ∫ u, p u ∂μ)
    (hd : ∀ v : X, (∫ u, |fderiv ℝ p u v| ∂μ) ≤ K * ‖v‖ * (∫ u, p u ∂μ)) :
    Density X μ K := by
  let m := ∫ u, p u ∂μ
  have hm' : 0 < m := hm
  refine ⟨(fun u => p u / m), hp.continuous.div_const m,
    (fun u => div_nonneg (hn u) hm'.le), ?_, ?_, ?_⟩
  · intro u hu
    apply hs u
    intro h
    exact hu (by simp [h])
  · rw [integral_div]
    exact div_self hm'.ne'
  · intro v
    simp_rw [← sub_div, abs_div, abs_of_pos hm', integral_div]
    exact (div_le_iff₀ hm').mpr ((translate_bound μ p hp hc v).trans (hd v))

end DualExt
