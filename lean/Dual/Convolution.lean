import Dual.Density

noncomputable section
open MeasureTheory Metric

namespace DualExt

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X]
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {A : Set X} {f : X → Z} {μ : Measure X} {K : ℝ}

private def averageAt (n : Near A f) (k : Density X μ K)
    (r : ℝ) (y : X) : Z :=
  ∫ u, k.p u • n.b (y + (r / 2) • u) ∂μ

/-- Center both integrands at the same value, including after changing variables. -/
private def centeredAt (n : Near A f) (k : Density X μ K)
    (r : ℝ) (x y : X) (u : X) : Z :=
  k.p u • (n.b (y + (r / 2) • u) - n.b x)

omit [BorelSpace X] in
private lemma sample_dist (k : Density X μ K)
    {r : ℝ} (hr : 0 < r) (x y : X) {u : X} (hu : k.p u ≠ 0) :
    dist (y + (r / 2) • u) x ≤ r + dist x y := by
  have h : dist (y + (r / 2) • u) y ≤ r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    nlinarith only [mul_le_mul_of_nonneg_left (k.supp u hu) hr.le]
  exact (dist_triangle _ y x).trans (add_le_add h (dist_comm y x).le)

omit [NormedSpace ℝ X] [BorelSpace X] [NormedSpace ℝ Z] [CompleteSpace Z] in
private lemma sample_bound (n : Near A f) {r : ℝ} {x : X}
    (hx : infDist x A ≤ 4 * r) (z : X) :
    ‖n.b z - n.b x‖ ≤ 16 * r + 3 * dist z x := by
  rw [← dist_eq_norm]
  have hd : infDist z A ≤ infDist x A + dist z x := infDist_le_infDist_add_dist
  linarith only [n.bound z x, hx, hd]

omit [BorelSpace X] [CompleteSpace Z] in
private lemma centered_bound (n : Near A f) (k : Density X μ K)
    {r : ℝ} (hr : 0 < r) {x : X} (hx : infDist x A ≤ 4 * r) (y : X) (u : X) :
    ‖centeredAt n k r x y u‖ ≤ k.p u * (16 * r + 3 * (r + dist x y)) := by
  by_cases hu : k.p u = 0
  · simp [centeredAt, hu]
  rw [centeredAt, norm_smul, Real.norm_eq_abs, abs_of_nonneg (k.nonneg u)]
  apply mul_le_mul_of_nonneg_left _ (k.nonneg u)
  exact (sample_bound n hx _).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sample_dist k hr x y hu) (by norm_num)))

omit [CompleteSpace Z] in
private lemma centered_integrable (n : Near A f) (k : Density X μ K)
    {r : ℝ} (hr : 0 < r) {x : X}
    (hx : infDist x A ≤ 4 * r) (y : X) :
    Integrable (centeredAt n k r x y) μ := by
  have hc : Continuous (fun u => y + (r / 2) • u) :=
    continuous_const.add (continuous_const.smul continuous_id)
  have hb : StronglyMeasurable (fun u => n.b (y + (r / 2) • u)) :=
    n.meas.comp_measurable hc.measurable
  have hs : StronglyMeasurable (centeredAt n k r x y) :=
    k.cont.stronglyMeasurable.smul (hb.sub (stronglyMeasurable_const (b := n.b x)))
  exact ((integrable_of_integral_eq_one k.mass).mul_const
    (16 * r + 3 * (r + dist x y))).mono' hs.aestronglyMeasurable
      (ae_of_all _ (centered_bound n k hr hx y))

private lemma centered_integral (n : Near A f) (k : Density X μ K)
    {r : ℝ} (hr : 0 < r) {x : X}
    (hx : infDist x A ≤ 4 * r) (y : X) :
    averageAt n k r y - n.b x = ∫ u, centeredAt n k r x y u ∂μ := by
  apply sub_eq_iff_eq_add.mpr
  have hi := (integrable_of_integral_eq_one k.mass).smul_const (n.b x)
  calc
    _ = ∫ u, centeredAt n k r x y u + k.p u • n.b x ∂μ := by
      simp only [averageAt, centeredAt, smul_sub, sub_add_cancel]
    _ = _ := by
      rw [integral_add (centered_integrable n k hr hx y) hi,
        integral_smul_const, k.mass, one_smul]

private lemma average_close (n : Near A f) (k : Density X μ K)
    {r : ℝ} (hr : 0 < r) {x : X} (hx : infDist x A ≤ 4 * r) :
    dist (averageAt n k r x) (n.b x) ≤ 20 * r := by
  rw [dist_eq_norm, centered_integral n k hr hx x]
  have hi := (integrable_of_integral_eq_one k.mass).mul_const
    (16 * r + 3 * (r + dist x x))
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ (centered_bound n k hr hx x))).trans ?_
  rw [integral_mul_const, k.mass, dist_self]
  linarith only [hr]

omit [BorelSpace X] [CompleteSpace Z] in
private lemma centered_difference (n : Near A f) (k : Density X μ K)
    {r : ℝ} (hr : 0 < r) {x y : X}
    (hx : infDist x A ≤ 4 * r) (hxy : dist x y ≤ r)
    {v : X} (hv : (r / 2) • v = y - x) (u : X) :
    ‖centeredAt n k r x y (u - v) - centeredAt n k r x x u‖ ≤
      |k.p (u - v) - k.p u| * (25 * r) := by
  have hz : y + (r / 2) • (u - v) = x + (r / 2) • u := by
    rw [smul_sub, hv]
    abel
  simp only [centeredAt, hz]
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  by_cases hzero : k.p (u - v) - k.p u = 0
  · simp [hzero]
  have hd : dist (x + (r / 2) • u) x ≤ 2 * r := by
    by_cases hu : k.p u = 0
    · have hne : k.p (u - v) ≠ 0 := by
        intro he
        apply hzero
        rw [he, hu, sub_self]
      rw [← hz]
      linarith only [sample_dist k hr x y hne, hxy]
    · have h := sample_dist k hr x x hu
      rw [dist_self] at h
      linarith only [h, hr]
  exact mul_le_mul_of_nonneg_left
    (by linarith only [sample_bound n hx (x + (r / 2) • u), hd, hr]) (abs_nonneg _)

variable [μ.IsAddHaarMeasure]

private lemma average_lip (n : Near A f) (hK : 1 ≤ K) (k : Density X μ K)
    {r : ℝ} (hr : 0 < r) {x y : X}
    (hx : infDist x A ≤ 4 * r) (hxy : dist x y ≤ r) :
    dist (averageAt n k r x) (averageAt n k r y) ≤
      25 * (K * 2) * dist x y := by
  let v : X := (r / 2)⁻¹ • (y - x)
  have hv' : (r / 2) • v = y - x := smul_inv_smul₀ (half_pos hr).ne' _
  have hvbound : r * ‖v‖ ≤ 2 * dist x y := by
    have he := congrArg norm hv'
    rw [norm_smul_of_nonneg (half_pos hr).le, ← dist_eq_norm, dist_comm y x] at he
    linarith only [he]
  have hi := integrable_of_integral_eq_one k.mass
  have hj := ((hi.comp_sub_right v).sub' hi).abs.mul_const (25 * r)
  have hcx := centered_integrable n k hr hx x
  have hcy := centered_integrable n k hr hx y
  rw [dist_comm, dist_eq_norm,
    ← sub_sub_sub_cancel_right (averageAt n k r y) (averageAt n k r x) (n.b x),
    centered_integral n k hr hx y, centered_integral n k hr hx x,
    ← integral_sub_right_eq_self (centeredAt n k r x y) v,
    ← integral_sub (hcy.comp_sub_right v) hcx]
  refine (norm_integral_le_of_norm_le hj
    (ae_of_all _ (centered_difference n k hr hx hxy hv'))).trans ?_
  rw [integral_mul_const]
  calc
    _ ≤ (K * ‖v‖) * (25 * r) :=
      mul_le_mul_of_nonneg_right (k.shift v) (by positivity)
    _ = (25 * K) * (r * ‖v‖) := by ring
    _ ≤ (25 * K) * (2 * dist x y) :=
      mul_le_mul_of_nonneg_left hvbound (by linarith only [hK])
    _ = _ := by ring

/-- A bounded support and a translation estimate give averages at every positive scale. -/
theorem hasSmooth (_ha : A.Nonempty) (n : Near A f) (hK : 1 ≤ K)
    (k : Density X μ K) : Nonempty (Smooth A n.b (K * 2)) :=
  ⟨{ F := averageAt n k
     close := fun _ hr _ hx => average_close n k hr hx
     lip := fun _ hr _ _ hx hxy => average_lip n hK k hr hx hxy }⟩

end DualExt
