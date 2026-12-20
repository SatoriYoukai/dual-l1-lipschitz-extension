import Dual.LinDefs

noncomputable section
open MeasureTheory
open scoped unitInterval Function
namespace DualExt

private def cellIntegral (s : Set I) : LOne →ₗ[ℝ] ℝ where
  toFun u := ∫ t in s, u t
  map_add' u v := by
    calc
      (∫ t in s, (u + v) t) = ∫ t in s, u t + v t :=
        integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add u v))
      _ = _ := integral_add (L1.integrable_coeFn u).integrableOn
        (L1.integrable_coeFn v).integrableOn
  map_smul' a u := by
    calc
      (∫ t in s, (a • u) t) = ∫ t in s, a • u t :=
        integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul a u))
      _ = _ := integral_smul a (fun t => u t)

/-- On a sign-homogeneous cell taking the integral before absolute value loses nothing. -/
private lemma cellIntegral_lower (s : Set I) (hs : MeasurableSet s) (u : LOne)
    (hp : (∀ t ∈ s, 0 ≤ u t) ∨ (∀ t ∈ s, u t ≤ 0)) :
    (∫ t in s, ‖u t‖) ≤ |cellIntegral s u| := by
  change (∫ t in s, ‖u t‖) ≤ |∫ t in s, u t|
  rcases hp with hp | hp
  · calc
      _ = ∫ t in s, u t := setIntegral_congr_fun hs (fun t ht => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hp t ht)])
      _ ≤ _ := le_abs_self _
  · calc
      _ = ∫ t in s, -u t := setIntegral_congr_fun hs (fun t ht => by
        rw [Real.norm_eq_abs, abs_of_nonpos (hp t ht)])
      _ = -(∫ t in s, u t) := integral_neg _
      _ ≤ _ := neg_le_abs _

/-- A simultaneous sign partition gives a finite-dimensional contraction
isometric on any prescribed finite sample of L¹. -/
theorem exactDiscretize (S : Finset LOne) :
    ∃ n : ℕ, ∃ P : LOne →ₗ[ℝ] Cube n, (∀ u, cost (P u) ≤ ‖u‖) ∧
      ∀ u ∈ S, ‖u‖ ≤ cost (P u) := by
  classical
  let J := ↥S → Prop
  let code : I → J := fun t v => 0 ≤ v.val t
  have hcode : Measurable code := by
    apply measurable_pi_lambda
    intro v
    exact measurableSet_setOfPred.mp
      (measurableSet_le measurable_const (Lp.stronglyMeasurable v.val).measurable)
  let n := Fintype.card J
  let e : Fin n ≃ J := (Fintype.equivFin J).symm
  let s : Fin n → Set I := fun i => {t | code t = e i}
  have hs (i : Fin n) : MeasurableSet (s i) :=
    hcode (measurableSet_singleton (e i))
  have hdis : Pairwise (Disjoint on s) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro t ht ht'
    change code t = e i at ht
    change code t = e j at ht'
    exact hij (e.injective (ht.symm.trans ht'))
  have hcov : (⋃ i, s i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    exact Set.mem_iUnion.mpr ⟨e.symm (code t), (e.apply_symm_apply _).symm⟩
  have hsum (u : LOne) : ‖u‖ = ∑ i, ∫ t in s i, ‖u t‖ := by
    have h := integral_iUnion_fintype (μ := volume) (f := fun t => ‖u t‖)
      hs hdis (fun _ => (L1.integrable_coeFn u).norm.integrableOn)
    rw [hcov, Measure.restrict_univ] at h
    exact (L1.norm_eq_integral_norm u).trans h
  let P : LOne →ₗ[ℝ] Cube n := LinearMap.pi (fun i => cellIntegral (s i))
  refine ⟨n, P, ?_, ?_⟩
  · intro u
    rw [hsum u]
    unfold cost
    apply Finset.sum_le_sum
    intro i _
    change |∫ t in s i, u t| ≤ ∫ t in s i, ‖u t‖
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_integral_norm _
  · intro u hu
    rw [hsum u]
    unfold cost
    apply Finset.sum_le_sum
    intro i _
    apply cellIntegral_lower _ (hs i) u
    let v : ↥S := ⟨u, hu⟩
    by_cases h : e i v
    · left
      intro t ht
      change code t = e i at ht
      exact (congrFun ht v).mpr h
    · right
      intro t ht
      change code t = e i at ht
      have hn : ¬0 ≤ u t := fun ht0 => h ((congrFun ht v).mp ht0)
      exact (lt_of_not_ge hn).le

theorem linDiscretize : DiscreteInput := by
  intro S
  obtain ⟨n, P, hP, hS⟩ := exactDiscretize S
  refine ⟨n, P, hP, ?_⟩
  intro u hu
  linarith [hS u hu, norm_nonneg u]

end DualExt
