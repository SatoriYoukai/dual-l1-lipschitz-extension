import Dual.Definitions

noncomputable section
open MeasureTheory
open scoped unitInterval NNReal
namespace DualExt

/-- Send each real polynomial to its restriction on the probability interval. -/
private def polyToOne : Polynomial ℝ →ₗ[ℝ] LOne :=
  (ContinuousMap.toLp (E := ℝ) 1 (volume : Measure I) ℝ).toLinearMap.comp
    (Polynomial.toContinuousMapOnAlgHom I).toLinearMap

private lemma polyToOne_ae (p : Polynomial ℝ) :
    ∀ᵐ t : I ∂volume, polyToOne p t = p.eval (t : ℝ) := by
  exact ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 1) (volume : Measure I)
    (p.toContinuousMapOn I)

private lemma polyToOne_injective : Function.Injective polyToOne := by
  intro p q h
  apply Polynomial.eq_of_infinite_eval_eq
  intro hfin
  have ht : {t : I | p.eval (t : ℝ) = q.eval (t : ℝ)}.Finite :=
    hfin.preimage Subtype.val_injective.injOn
  have hp := polyToOne_ae p
  rw [h] at hp
  obtain ⟨t, ht', hp', hq'⟩ :=
    ((ht.countable.ae_notMem volume).and (hp.and (polyToOne_ae q))).exists
  exact ht' (hp'.symm.trans hq')

private lemma intoOne (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : ∃ T : E →ₗ[ℝ] LOne, Function.Injective T := by
  let b := Module.finBasis ℝ E
  let v : Fin (Module.finrank ℝ E) → Polynomial ℝ :=
    fun i => Polynomial.basisMonomials ℝ i.val
  have hv : LinearIndependent ℝ v :=
    (Polynomial.basisMonomials ℝ).linearIndependent.comp _ Fin.val_injective
  exact ⟨polyToOne.comp (b.constr ℝ v),
    polyToOne_injective.comp (b.injective_constr_of_linearIndependent hv)⟩

/-- The infimum defining the metric distortion is over a nonempty set. -/
theorem distortion_nonempty (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] : (distortions X).Nonempty := by
  obtain ⟨T, hT⟩ := intoOne (StrongDual ℝ X)
  obtain ⟨K, hK, hanti⟩ := T.injective_iff_antilipschitz.mp hT
  let L : ℝ := ‖T.toContinuousLinearMap‖
  have hpos : 0 < (K : ℝ) := hK
  have hupper : ∀ x y, dist (T x) (T y) ≤ L * dist x y :=
    T.toContinuousLinearMap.lipschitz.dist_le_mul
  refine ⟨max 1 (L * (K : ℝ)), le_max_left _ _, T, (K : ℝ)⁻¹, inv_pos.mpr hpos, ?_⟩
  intro x y
  refine ⟨?_, (hupper x y).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)⟩
  · rw [inv_mul_le_iff₀ hpos]
    exact hanti.le_mul_dist x y
  · calc
      L = L * (K : ℝ) * (K : ℝ)⁻¹ := (mul_inv_cancel_right₀ hpos.ne' L).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_pos.mpr hpos).le

end DualExt
