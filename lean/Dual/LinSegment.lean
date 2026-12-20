import Dual.LinDefs

noncomputable section
open Metric Set
namespace DualExt

/-- One mesh works simultaneously for all base points in the compact set.
The estimate is obtained by applying the mean-value inequality on each cell. -/
private theorem segmentGrid {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : ℝ} (hs : 0 < s)
    (G : E → F) (hG : ContDiff ℝ 1 G) (v : E)
    (hlarge : ∀ x, 19 / 20 * s ≤ dist (G (x + v)) (G x))
    (K : Set E) (hK : IsCompact K) :
    ∃ n : ℕ, 0 < n ∧ ∃ t : Fin n → ℝ, (∀ j, t j ∈ Icc (0 : ℝ) 1) ∧
    ∀ x ∈ K, 9 / 10 * s * (n : ℝ) ≤
      ∑ j, ‖fderiv ℝ G (x + t j • v) v‖ := by
  let D : E × ℝ → ℝ := fun p => ‖fderiv ℝ G (p.1 + p.2 • v) v‖
  have hc : Continuous D := by
    have hmap : Continuous (fun p : E × ℝ => p.1 + p.2 • v) :=
      continuous_fst.add (continuous_snd.smul continuous_const)
    exact (((hG.continuous_fderiv (by simp)).comp hmap).clm_apply continuous_const).norm
  have hu := (hK.prod (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))).uniformContinuousOn_of_continuous
    hc.continuousOn
  obtain ⟨δ, hδ, hosc⟩ := (Metric.uniformContinuousOn_iff.mp hu) (s/20) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  let n : ℕ := m + 1
  have hn : 0 < n := Nat.succ_pos _
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hmesh : 1 / (n : ℝ) < δ := by simpa [n] using hm
  let a : ℕ → ℝ := fun i => (i : ℝ) / n
  have hstep (i : ℕ) : a (i+1) - a i = 1 / (n : ℝ) := by
    simp only [a, Nat.cast_add, Nat.cast_one, add_div]
    ring
  have hgrid (i : ℕ) (hi : i ≤ n) : a i ∈ Icc (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · unfold a
      positivity
    · exact (div_le_one hn').2 (by exact_mod_cast hi)
  refine ⟨n, hn, fun j => a j.val, fun j => hgrid j.val j.isLt.le, ?_⟩
  intro x hx
  let H : ℝ → F := fun u => G (x + u • v)
  let H' : ℝ → F := fun u => fderiv ℝ G (x + u • v) v
  have hH (u : ℝ) : HasDerivAt H (H' u) u := by
    have hline : HasDerivAt (fun z : ℝ => x + z • v) v u := by
      simpa only [one_smul] using (((hasDerivAt_id' u).smul_const v).const_add x)
    exact ((hG.differentiable (by simp)) (x + u • v)).hasFDerivAt.comp_hasDerivAt u hline
  have hcell (i : ℕ) (hi : i < n) :
      dist (H (a i)) (H (a (i+1))) ≤ (D (x,a i) + s / 20) * (1 / (n : ℝ)) := by
    have ha := hgrid i hi.le
    have hb := hgrid (i+1) hi
    have hab : a i ≤ a (i+1) := by
      apply sub_nonneg.mp
      rw [hstep i]
      positivity
    have hbnd : ∀ u ∈ Ico (a i) (a (i+1)), ‖H' u‖ ≤ D (x,a i) + s / 20 := by
      intro u hu'
      have hu₀ : u ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hu'.1, hu'.2.le.trans hb.2⟩
      have hdist : dist (x,u) (x,a i) < δ := by
        rw [dist_prod_same_left, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu'.1)]
        exact (sub_lt_sub_right hu'.2 _).trans ((hstep i).trans_lt hmesh)
      have hh := hosc (x,u) ⟨hx,hu₀⟩ (x,a i) ⟨hx,ha⟩ hdist
      rw [Real.dist_eq] at hh
      change D (x,u) ≤ D (x,a i) + s / 20
      linarith [(abs_lt.mp hh).2]
    rw [dist_comm, dist_eq_norm, ← hstep i]
    exact norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u _ => (hH u).hasDerivWithinAt) hbnd _ (right_mem_Icc.mpr hab)
  have hsum : dist (H (a 0)) (H (a n)) ≤
      ∑ i ∈ Finset.range n, (D (x,a i) + s / 20) * (1 / (n : ℝ)) :=
    (dist_le_range_sum_dist (fun i => H (a i)) n).trans
      (Finset.sum_le_sum fun i hi => hcell i (Finset.mem_range.mp hi))
  have hbig : 19 / 20 * s ≤ dist (H (a 0)) (H (a n)) := by
    rw [dist_comm]
    simpa [H, a, div_self hn'.ne'] using hlarge x
  have htotal := hbig.trans hsum
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← div_eq_mul_one_div, le_div_iff₀ hn'] at htotal
  change 9 / 10 * s * (n : ℝ) ≤ ∑ j : Fin n, D (x, a j.val)
  rw [Fin.sum_univ_eq_sum_range (fun i => D (x, a i))]
  linarith

theorem linSegment (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : SegmentInput E := by
  intro s hs G hG v _ hlarge K hK
  exact segmentGrid hs G hG v hlarge K hK

end DualExt
