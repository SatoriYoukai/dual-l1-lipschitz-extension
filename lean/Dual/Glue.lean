import Dual.Basic

noncomputable section
open Metric
namespace DualExt
namespace Dyadic

/-- A hat function, equal to one at t and vanishing outside (t/2,2t). -/
def w (t r : ℝ) : ℝ := max 0 (min (2 * (r / t) - 1) (2 - r / t))

lemma w_nn (t r : ℝ) : 0 ≤ w t r := le_max_left _ _

lemma w_le (t r : ℝ) : w t r ≤ 1 := by
  unfold w
  refine max_le zero_le_one ?_
  rcases le_total (r / t) 1 with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

lemma w_lo {t r : ℝ} (ht : 0 < t) (h : 2 * r ≤ t) : w t r = 0 := by
  unfold w
  apply max_eq_left
  apply (min_le_left _ _).trans
  have : r / t ≤ 1/2 := (div_le_iff₀ ht).2 (by linarith)
  linarith

lemma w_hi {t r : ℝ} (ht : 0 < t) (h : 2 * t ≤ r) : w t r = 0 := by
  unfold w
  apply max_eq_left
  exact (min_le_right _ _).trans (sub_nonpos.mpr ((le_div_iff₀ ht).2 h))

lemma w_pair {t r : ℝ} (ht : 0 < t) (h : t ≤ r) (h' : r ≤ t * 2) :
    w t r + w (t * 2) r = 1 := by
  have a : 1 ≤ r / t := (le_div_iff₀ ht).2 (by linarith)
  have b : r / t ≤ 2 := (div_le_iff₀ ht).2 (by linarith)
  have c : r / (t * 2) = (r / t) / 2 := by rw [div_div]
  unfold w
  rw [c, min_eq_right (by linarith : 2 - r / t ≤ 2 * (r / t) - 1),
    min_eq_left (by linarith : 2 * (r / t / 2) - 1 ≤ 2 - r / t / 2),
    max_eq_right (by linarith : 0 ≤ 2 - r / t),
    max_eq_right (by linarith : 0 ≤ 2 * (r / t / 2) - 1)]
  ring

lemma w_lip {t a b d : ℝ} (ht : 0 < t) (hd : 0 ≤ d)
    (hab : a ≤ b + d) (hba : b ≤ a + d) :
    |w t a - w t b| ≤ 2 * d / t := by
  have h1 : a / t - b / t ≤ d / t := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) ht.le
  have h2 : b / t - a / t ≤ d / t := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) ht.le
  rw [mul_div_assoc]
  unfold w
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_self, abs_zero]
    positivity
  · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_) <;>
      rw [abs_le] <;> constructor <;> linarith

def scale (j : ℤ) : ℝ := (2 : ℝ) ^ j

lemma scale_pos (j : ℤ) : 0 < scale j := by unfold scale; positivity

lemma scale_step (j : ℤ) : scale (j + 1) = scale j * 2 := by
  unfold scale
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one]

lemma scale_mono : Monotone scale :=
  fun _ _ h => zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) h

theorem supports (r : ℝ) (hr : 0 ≤ r) :
    ∃ I : Finset ℤ, I.card ≤ 2 ∧
      (∀ j, j ∉ I → w (scale j) r = 0) ∧
      (r ≠ 0 → ∑ j ∈ I, w (scale j) r = 1) := by
  by_cases hz : r = 0
  · refine ⟨∅, by simp, fun j _ => w_lo (scale_pos j) ?_, fun h => (h hz).elim⟩
    simpa [hz] using (scale_pos j).le
  obtain ⟨k, h, h'⟩ := exists_mem_Ico_zpow (lt_of_le_of_ne hr (Ne.symm hz))
    (by norm_num : (1:ℝ) < 2)
  change scale k ≤ r at h
  change r < scale (k + 1) at h'
  have hk : k ∉ ({k + 1} : Finset ℤ) := by simp
  refine ⟨{k, k + 1}, by simp [Finset.card_insert_of_notMem hk], ?_, ?_⟩
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    by_cases he : j < k
    · apply w_hi (scale_pos j)
      have hle := scale_mono (show j + 1 ≤ k by omega)
      rw [scale_step] at hle
      linarith
    · apply w_lo (scale_pos j)
      have hle := scale_mono (show k + 1 + 1 ≤ j by omega)
      rw [scale_step (k+1)] at hle
      linarith
  · intro _
    rw [Finset.sum_insert hk, Finset.sum_singleton, scale_step]
    rw [scale_step] at h'
    exact w_pair (scale_pos k) h h'.le

variable {X Z : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {A : Set X} {f : X → Z} {K : ℝ}

lemma weighted_bound (t r : ℝ) (u : Z) : ‖w t r • u‖ ≤ ‖u‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (w_nn t r)]
  exact mul_le_of_le_one_left (norm_nonneg u) (w_le t r)

lemma one_scale (n : Near A f) (hK : 1 ≤ K) (s : Smooth A n.b K)
    (x y : X) {t : ℝ} (ht : 0 < t) :
    ‖w t (infDist x A) • (s.F t x - n.b x) -
      w t (infDist y A) • (s.F t y - n.b x)‖ ≤ 100 * K * dist x y := by
  have hd : 0 ≤ dist x y := dist_nonneg
  have hk : dist x y ≤ K * dist x y := le_mul_of_one_le_left hd hK
  have hxy : infDist x A ≤ infDist y A + dist x y := infDist_le_infDist_add_dist
  have hyx : infDist y A ≤ infDist x A + dist x y := by
    rw [dist_comm x y]
    exact infDist_le_infDist_add_dist
  by_cases h : dist x y ≤ t
  · by_cases hx : infDist x A ≤ 4 * t
    · have he :
          w t (infDist x A) • (s.F t x - n.b x) -
            w t (infDist y A) • (s.F t y - n.b x) =
          (w t (infDist x A) - w t (infDist y A)) • (s.F t x - n.b x) +
            w t (infDist y A) • (s.F t x - s.F t y) := by
        simp only [sub_smul, smul_sub]
        abel
      rw [he]
      apply (norm_add_le _ _).trans
      have h1 :
          ‖(w t (infDist x A) - w t (infDist y A)) • (s.F t x - n.b x)‖ ≤
            40 * dist x y := by
        rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
        calc
          _ ≤ (2 * dist x y / t) * (20 * t) :=
            mul_le_mul (w_lip ht hd hxy hyx) (s.close t ht x hx)
              dist_nonneg (by positivity)
          _ = _ := by field_simp; ring
      have h2 := weighted_bound t (infDist y A) (s.F t x - s.F t y)
      have hl := s.lip t ht x y hx h
      rw [dist_eq_norm (s.F t x) (s.F t y)] at hl
      linarith only [hd, hk, h1, h2, hl]
    · rw [w_hi ht (by linarith : 2 * t ≤ infDist x A),
        w_hi ht (by linarith : 2 * t ≤ infDist y A), zero_smul, zero_smul,
        sub_zero, norm_zero]
      linarith
  · have h1 : ‖w t (infDist x A) • (s.F t x - n.b x)‖ ≤ 20 * t := by
      by_cases hx : infDist x A ≤ 4 * t
      · apply (weighted_bound _ _ _).trans
        rw [← dist_eq_norm]
        exact s.close t ht x hx
      · rw [w_hi ht (by linarith : 2 * t ≤ infDist x A), zero_smul, norm_zero]
        positivity
    have h2 : ‖w t (infDist y A) • (s.F t y - n.b x)‖ ≤ 36 * t + 3 * dist x y := by
      by_cases hy : infDist y A ≤ 4 * t
      · apply (weighted_bound _ _ _).trans
        rw [← dist_eq_norm]
        apply (dist_triangle _ (n.b y) _).trans
        rw [dist_comm (n.b y) (n.b x)]
        linarith only [s.close t ht y hy, n.bound x y, hxy, hy]
      · rw [w_hi ht (by linarith : 2 * t ≤ infDist y A), zero_smul, norm_zero]
        positivity
    apply (norm_sub_le _ _).trans
    linarith only [hd, hk, h1, h2, h]

/-- Recenter at the same vector on both sides of a two-point estimate. -/
lemma recenter (b z : Z) (r : ℝ) (G : ℤ → Z) (I S : Finset ℤ) (hIS : I ⊆ S)
    (hzero : ∀ j, j ∉ I → w (scale j) r = 0)
    (hmass : r ≠ 0 → ∑ j ∈ I, w (scale j) r = 1) :
    (if r = 0 then b else ∑ j ∈ I, w (scale j) r • G j) - z =
    (if r = 0 then b - z else 0) + ∑ j ∈ S, w (scale j) r • (G j - z) := by
  have he : ∑ j ∈ I, w (scale j) r • (G j - z) =
      ∑ j ∈ S, w (scale j) r • (G j - z) := by
    refine Finset.sum_subset hIS fun j _ hj => ?_
    rw [hzero j hj, zero_smul]
  rw [← he]
  by_cases h : r = 0
  · have hz : ∀ j, w (scale j) r = 0 := fun j =>
      w_lo (scale_pos j) (by simpa [h] using (scale_pos j).le)
    simp only [if_pos h, hz, zero_smul, Finset.sum_const_zero, add_zero]
  · simp only [if_neg h, zero_add, smul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_smul, hmass h, one_smul]

end Dyadic
open DualExt.Dyadic

variable {X Z : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Glue the fixed-scale approximations using two adjacent dyadic scales per point. -/
theorem glue {A : Set X} {f : X → Z} {K : ℝ} (_ha : A.Nonempty)
    (n : Near A f) (hK : 1 ≤ K) (s : Smooth A n.b K) :
    Extends A f (1000 * K) := by
  classical
  choose I hcard hzero hmass using
    (fun x : X => supports (infDist x A) infDist_nonneg)
  let F : X → Z := fun x =>
    if infDist x A = 0 then n.b x
    else ∑ j ∈ I x, w (scale j) (infDist x A) • s.F (scale j) x
  refine ⟨F, ?_, ?_⟩
  · intro x hx
    simp only [F, infDist_zero_of_mem hx, if_true]
    exact n.eqOn hx
  intro x y
  let S := I x ∪ I y
  have hc : S.card ≤ 4 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (hcard x) (hcard y))
  have hd : 0 ≤ dist x y := dist_nonneg
  have hk : dist x y ≤ K * dist x y := le_mul_of_one_le_left hd hK
  let g : X → ℤ → Z := fun a j =>
    w (scale j) (infDist a A) • (s.F (scale j) a - n.b x)
  have hsum : ‖∑ j ∈ S, (g x j - g y j)‖ ≤ 400 * K * dist x y := by
    calc
      _ ≤ ∑ _j ∈ S, 100 * K * dist x y :=
        (norm_sum_le S _).trans (Finset.sum_le_sum (fun j _ => one_scale n hK s x y (scale_pos j)))
      _ = (S.card : ℝ) * (100 * K * dist x y) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (100 * K * dist x y) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by linarith)
      _ = _ := by ring
  rw [Finset.sum_sub_distrib] at hsum
  have hfx : F x - n.b x = ∑ j ∈ S, g x j := by
    have h := recenter (n.b x) (n.b x) (infDist x A) (fun j => s.F (scale j) x)
      (I x) S Finset.subset_union_left (hzero x) (hmass x)
    simpa only [sub_self, ite_self, zero_add] using h
  have hfy : F y - n.b x =
      (if infDist y A = 0 then n.b y - n.b x else 0) + ∑ j ∈ S, g y j :=
    recenter (n.b y) (n.b x) (infDist y A) (fun j => s.F (scale j) y)
      (I y) S Finset.subset_union_right (hzero y) (hmass y)
  have hb : ‖(if infDist y A = 0 then n.b y - n.b x else 0 : Z)‖ ≤ 3 * dist x y := by
    by_cases hy : infDist y A = 0
    · rw [if_pos hy, ← dist_eq_norm, dist_comm (n.b y)]
      have hxy : infDist x A ≤ infDist y A + dist x y := infDist_le_infDist_add_dist
      linarith only [hy, hxy, n.bound x y]
    · rw [if_neg hy, norm_zero]
      positivity
  have he : F x - F y = ((∑ j ∈ S, g x j) - ∑ j ∈ S, g y j) -
      (if infDist y A = 0 then n.b y - n.b x else 0) := by
    rw [← sub_sub_sub_cancel_right (F x) (F y) (n.b x), hfx, hfy]
    abel
  rw [dist_eq_norm, he]
  apply (norm_sub_le _ _).trans
  linarith only [hsum, hb, hk, hd]

end DualExt
