import Dual.Basic

/-! Integrate directional integration-by-parts identities first in the frame,
then in the specified direction. The weights need not be exact Lewis weights. -/
noncomputable section
open MeasureTheory
namespace DualExt

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {m : ℕ}

/-- Summing the given integration identities against a fixed finite weight system. -/
theorem sum_moment {J B : Fin m → X → ℝ} (w : Fin m → ℝ)
    (hJ : ∀ i, Integrable (J i) μ) (hB : ∀ i, Integrable (B i) μ)
    (h : ∀ i, 2 * (∫ x, J i x ∂μ) = ∫ x, B i x ∂μ) :
    Integrable (fun x ↦ ∑ i, w i * J i x) μ ∧
    Integrable (fun x ↦ ∑ i, w i * B i x) μ ∧
    2 * (∫ x, ∑ i, w i * J i x ∂μ) = ∫ x, ∑ i, w i * B i x ∂μ := by
  have hj (i : Fin m) : Integrable (fun x ↦ w i * J i x) μ := (hJ i).const_mul _
  have hb (i : Fin m) : Integrable (fun x ↦ w i * B i x) μ := (hB i).const_mul _
  refine ⟨integrable_finsetSum _ fun i _ ↦ hj i, integrable_finsetSum _ fun i _ ↦ hb i, ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ hj i, integral_finsetSum _ fun i _ ↦ hb i,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [integral_const_mul, integral_const_mul, mul_left_comm, h i]

theorem moment_budget {P Q H R : X → ℝ} {n : ℝ} (hn : 0 < n)
    (hP : Integrable P μ) (hQ : Integrable Q μ)
    (hH : Integrable H μ) (hR : Integrable R μ)
    (hm : 2 * (∫ x, H x ∂μ) = ∫ x, R x ∂μ)
    (hu : ∀ x, R x ≤ 2 * n * P x + H x)
    (hw : ∀ x, 2 * n * (Q x - P x) ≤ H x) :
    (∫ x, H x ∂μ) ≤ 2 * n * (∫ x, P x ∂μ) ∧
      (∫ x, Q x ∂μ) ≤ 2 * (∫ x, P x ∂μ) := by
  have h := integral_mono hR (((hP.const_mul (2 * n))).add hH) hu
  rw [integral_add' (hP.const_mul (2 * n)) hH, integral_const_mul] at h
  have h₁ : (∫ x, H x ∂μ) ≤ 2 * n * (∫ x, P x ∂μ) := by linarith only [hm, h]
  have h₂ := integral_mono ((hQ.sub hP).const_mul (2 * n)) hH hw
  rw [integral_const_mul, integral_sub' hQ hP] at h₂
  refine ⟨h₁, ?_⟩
  have h₃ := le_of_mul_le_mul_left (h₂.trans h₁) (show 0 < 2 * n by positivity)
  linarith only [h₃]

theorem moment_direction {P Q H J B F : X → ℝ} {n d t : ℝ}
    (ht : 0 < t) (hteq : t ^ 2 = d ^ 2 * n)
    (hP : Integrable P μ) (hQ : Integrable Q μ)
    (hH : Integrable H μ) (hJ : Integrable J μ) (hB : Integrable B μ)
    (h₁ : (∫ x, H x ∂μ) ≤ 2 * n * (∫ x, P x ∂μ))
    (h₂ : (∫ x, Q x ∂μ) ≤ 2 * (∫ x, P x ∂μ))
    (hm : 2 * (∫ x, J x ∂μ) = ∫ x, B x ∂μ)
    (hu : ∀ x, B x ≤ d ^ 2 * (2 * n * P x + H x))
    (hf : ∀ x, t * |F x| ≤ J x + t ^ 2 * Q x) :
    (∫ x, |F x| ∂μ) ≤ 4 * t * (∫ x, P x ∂μ) := by
  have h := integral_mono hB (((hP.const_mul (2 * n)).add hH).const_mul (d ^ 2)) hu
  rw [integral_const_mul, integral_add' (hP.const_mul (2 * n)) hH, integral_const_mul] at h
  have hj : (∫ x, J x ∂μ) ≤ 2 * t ^ 2 * (∫ x, P x ∂μ) := by
    rw [hteq]
    linarith only [hm, h, mul_le_mul_of_nonneg_left h₁ (sq_nonneg d)]
  have hb : (∫ x, t * |F x| ∂μ) ≤ ∫ x, J x + t ^ 2 * Q x ∂μ :=
    integral_mono_of_nonneg (ae_of_all _ (fun x ↦ mul_nonneg ht.le (abs_nonneg _)))
      (hJ.add (hQ.const_mul _)) (ae_of_all _ hf)
  rw [integral_const_mul, integral_add hJ (hQ.const_mul _), integral_const_mul] at hb
  apply le_of_mul_le_mul_left _ ht
  linarith only [hb, hj, mul_le_mul_of_nonneg_left h₂ (sq_nonneg t)]

end DualExt

