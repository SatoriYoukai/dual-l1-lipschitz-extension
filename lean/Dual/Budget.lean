import Dual.Moments
import Dual.Cutoff

noncomputable section
open MeasureTheory
namespace DualExt.CutoffData

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n m : ℕ}
  (d : CutoffData X n)

private lemma young_gradient (x v : X) (t : ℝ) :
    t * |fderiv ℝ d.P x v| ≤ d.Q x * (d.φ x v)^2 + t^2 * d.Q x := by
  have h := mul_nonneg (d.Q_nonneg x) (sq_nonneg (|d.φ x v| - t))
  rw [sub_sq, sq_abs] at h
  rw [d.dP, abs_mul, abs_mul, abs_of_nonneg (d.Q_nonneg x)]
  norm_num
  linarith only [h]

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [μ.IsAddHaarMeasure]

theorem direction_estimate (a : Fin m → X) (w : Fin m → ℝ)
    (E : X → ℝ) (v : X) (b : ℝ) (hb : 0 < b)
    (he : ∀ x, E x = ∑ i, w i * (d.φ x (a i))^2)
    (hw : ∀ x, 2 * d.W x ≤ E x)
    (htr : ∀ x, (∑ i, w i * d.L x (a i) (a i)) ≤ 2 * (n:ℝ) + E x)
    (hv : ∀ x, d.L x v v ≤ b^2 * (2 * (n:ℝ) + E x)) :
    (∫ x, |fderiv ℝ d.P x v| ∂μ) ≤ 4 * (b * Real.sqrt n) * (∫ x, d.P x ∂μ) := by
  let H (x : X) := d.Q x * E x
  let R (x : X) := d.P x * (∑ i, w i * d.L x (a i) (a i))
  have hH : H = fun x ↦ ∑ i, w i * (d.Q x * (d.φ x (a i)) ^ 2) := by
    funext x
    dsimp [H]
    rw [he, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
  have hR : R = fun x ↦ ∑ i, w i * (d.P x * d.L x (a i) (a i)) := by
    funext x
    dsimp [R]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
  have hs := sum_moment (J := fun i x ↦ d.Q x * (d.φ x (a i))^2)
    (B := fun i x ↦ d.P x * d.L x (a i) (a i)) w
    (fun i ↦ d.Q_sq_int μ (a i)) (fun i ↦ d.P_L_int μ (a i)) (fun i ↦ d.ibp μ (a i))
  rw [← hH, ← hR] at hs
  obtain ⟨hiH, hiR, hm⟩ := hs
  have hn : 0 < (n : ℝ) := by exact_mod_cast d.hn
  have hcommon (x : X) :
      d.P x * (2 * (n:ℝ) + E x) ≤ 2 * (n:ℝ) * d.P x + H x := by
    have hnn := (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (d.nonneg_W x)).trans (hw x)
    dsimp [H]
    linarith only [mul_le_mul_of_nonneg_right (d.P_le_Q x) hnn]
  have htrace (x : X) : R x ≤ 2 * (n:ℝ) * d.P x + H x :=
    (mul_le_mul_of_nonneg_left (htr x) (d.P_nonneg x)).trans (hcommon x)
  have hmass (x : X) : 2 * (n:ℝ) * (d.Q x - d.P x) ≤ H x := by
    dsimp [H]
    rw [mul_assoc, d.relation]
    linarith only [mul_le_mul_of_nonneg_left (hw x) (d.Q_nonneg x)]
  obtain ⟨hi, hq⟩ := moment_budget hn (d.P_int μ) (d.Q_int μ) hiH hiR hm htrace hmass
  have hu (x : X) : d.P x * d.L x v v ≤ b^2 * (2 * (n:ℝ) * d.P x + H x) := by
    calc
      _ ≤ d.P x * (b^2 * (2 * (n:ℝ) + E x)) :=
        mul_le_mul_of_nonneg_left (hv x) (d.P_nonneg x)
      _ = b^2 * (d.P x * (2 * (n:ℝ) + E x)) := mul_left_comm _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hcommon x) (sq_nonneg b)
  apply moment_direction (t := b * Real.sqrt n) (d := b) (n := (n:ℝ))
    (J := fun x ↦ d.Q x * (d.φ x v)^2) (B := fun x ↦ d.P x * d.L x v v)
    (F := fun x ↦ fderiv ℝ d.P x v)
    (by positivity) (by rw [mul_pow, Real.sq_sqrt hn.le])
    (d.P_int μ) (d.Q_int μ) hiH (d.Q_sq_int μ v) (d.P_L_int μ v)
    hi hq (d.ibp μ v) hu
  exact fun x ↦ d.young_gradient x v _

end DualExt.CutoffData
