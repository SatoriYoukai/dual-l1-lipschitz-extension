import Dual.Basic

noncomputable section
open MeasureTheory Metric Filter TopologicalSpace
open scoped Topology

namespace DualExt

variable {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
variable {Z : Type*} [NormedAddCommGroup Z]

omit [MeasurableSpace X] [BorelSpace X] in
/-- A dense sequence in A hits every ball whose radius exceeds the distance to A. -/
private lemma dense_hit {A : Set X} (ha : A.Nonempty) {d : ℕ → A} (hd : DenseRange d)
    {x : X} {r : ℝ} (hr : infDist x A < r) : ∃ k, dist x (d k : X) < r := by
  obtain ⟨y, hy, hxy⟩ := (infDist_lt_iff ha).mp hr
  obtain ⟨k, hk⟩ := hd.exists_dist_lt (⟨y, hy⟩ : A) (sub_pos.mpr hxy)
  change dist y (d k : X) < r - dist x y at hk
  exact ⟨k, (dist_triangle x y _).trans_lt (by linarith)⟩

/-- At points of the closure use radii tending to zero. Elsewhere all
approximants use exactly the same first dense point. -/
private lemma near_approximants [SecondCountableTopology X]
    {A : Set X} (ha : A.Nonempty) (f : X → Z) :
    ∃ (p : ℕ → X → A) (r : ℕ → X → ℝ),
      (∀ n, StronglyMeasurable (fun x => f (p n x : X))) ∧
      (∀ n x, dist x (p n x : X) < r n x) ∧
      (∀ x, Tendsto (fun n => r n x) atTop (𝓝 (2 * infDist x A))) ∧
      (∀ x, x ∉ closure A → ∀ n, p n x = p 0 x) := by
  classical
  let _ : Nonempty A := ha.to_subtype
  obtain ⟨d, hd⟩ := exists_dense_seq A
  let r : ℕ → X → ℝ := fun n x =>
    if x ∈ closure A then 1 / ((n : ℝ) + 1) else 2 * infDist x A
  have hm (n : ℕ) : Measurable (r n) := by
    exact Measurable.ite (p := fun x => x ∈ closure A) isClosed_closure.measurableSet
      measurable_const (measurable_const.mul (continuous_infDist_pt A).measurable)
  have hr (n : ℕ) (x : X) : infDist x A < r n x := by
    by_cases hx : x ∈ closure A
    · simp only [r, if_pos hx, infDist_zero_of_mem_closure hx]
      positivity
    · simp only [r, if_neg hx]
      linarith [(infDist_pos_iff_notMem_closure ha).mp hx]
  let P : ℕ → X → ℕ → Prop := fun n x k => dist x (d k : X) < r n x
  have hP (n : ℕ) (x : X) : ∃ k, P n x k := dense_hit ha hd (hr n x)
  let j : ℕ → X → ℕ := fun n x => Nat.find (hP n x)
  have hj (n : ℕ) : Measurable (j n) := by
    apply measurable_find (p := P n) (hP n)
    intro k
    exact measurableSet_lt (measurable_id.dist measurable_const) (hm n)
  refine ⟨fun n x => d (j n x), r, ?_, ?_, ?_, ?_⟩
  · intro n
    have hfd : StronglyMeasurable (fun k : ℕ => f (d k : X)) :=
      StronglyMeasurable.of_discrete
    exact hfd.comp_measurable (hj n)
  · exact fun n x => Nat.find_spec (hP n x)
  · intro x
    by_cases hx : x ∈ closure A
    · simp only [r, if_pos hx, infDist_zero_of_mem_closure hx, mul_zero]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    · simp only [r, if_neg hx]
      exact tendsto_const_nhds
  · intro x hx n
    apply congrArg d
    exact Nat.find_congr' (hp := hP n x) (hq := hP 0 x) (by
      intro k
      simp only [P, r, if_neg hx])

/-- A strongly measurable near-extension, with no separability assumption on Z. -/
theorem hasNear [NormedSpace ℝ X] [FiniteDimensional ℝ X] [CompleteSpace Z]
    {A : Set X} {f : X → Z} (ha : A.Nonempty) (hf : Short A f) :
    Nonempty (Near A f) := by
  obtain ⟨p, r, hm, hp, hr, hfix⟩ := near_approximants ha f
  let g : ℕ → X → Z := fun n x => f (p n x : X)
  have hlim (x : X) : ∃ z, Tendsto (fun n => g n x) atTop (𝓝 z) := by
    by_cases hx : x ∈ closure A
    · apply cauchySeq_tendsto_of_complete
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      have hzero : Tendsto (fun n => r n x) atTop (𝓝 0) := by
        simpa only [infDist_zero_of_mem_closure hx, mul_zero] using hr x
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hzero.eventually (gt_mem_nhds (half_pos hε)))
      refine ⟨N, fun m hm' n hn' => ?_⟩
      apply (hf _ (p m x).property _ (p n x).property).trans_lt
      apply (dist_triangle_left _ _ x).trans_lt
      linarith [hp m x, hp n x, hN m hm', hN n hn']
    · refine ⟨g 0 x, ?_⟩
      simp only [g, hfix x hx]
      exact tendsto_const_nhds
  choose b hb using hlim
  refine ⟨⟨b, ?_, ?_, ?_⟩⟩
  · exact stronglyMeasurable_of_tendsto (f := g) atTop hm (tendsto_pi_nhds.mpr hb)
  · intro x hx
    have hle : dist (b x) (f x) ≤ 2 * infDist x A := by
      refine le_of_tendsto_of_tendsto' ((hb x).dist tendsto_const_nhds) (hr x) ?_
      intro n
      exact (hf _ (p n x).property x hx).trans (by rw [dist_comm]; exact (hp n x).le)
    rw [infDist_zero_of_mem hx, mul_zero] at hle
    exact dist_eq_zero.mp (le_antisymm hle dist_nonneg)
  · intro x y
    refine le_of_tendsto_of_tendsto' ((hb x).dist (hb y))
      (((hr x).add tendsto_const_nhds).add (hr y)) ?_
    intro n
    apply (hf _ (p n x).property _ (p n y).property).trans
    apply (dist_triangle4 _ x y _).trans
    exact add_le_add (add_le_add (by rw [dist_comm]; exact (hp n x).le) le_rfl) (hp n y).le

end DualExt
