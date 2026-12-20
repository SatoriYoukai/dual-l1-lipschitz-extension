import Dual.Linearization
import Dual.BForm

noncomputable section
namespace DualExt

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- Use all finite linearization rows. No sparsification is used. -/
theorem coordinates {D : ℝ} (hD : D ∈ distortions X) :
    ∃ (m : ℕ) (a : Fin m → X), Total a ∧
      (∀ z : Cube m, ‖∑ i, z i • a i‖ ≤ ‖z‖) ∧
      (∀ x : X, ∃ z : Cube m, ∑ i, z i • a i = x ∧ ‖z‖ ≤ (2 * D) * ‖x‖) := by
  obtain ⟨m, L, hL⟩ := linearization X D hD
  have hpos : 0 < 2 * D := by linarith only [hD.1]
  let R := (2 * D)⁻¹ • L
  have h_1 (φ : StrongDual ℝ X) : ‖φ‖ ≤ 2 * D * cost (R φ) := by
    dsimp only [R]
    rw [LinearMap.smul_apply, cost_smul (inv_nonneg.mpr hpos.le),
      mul_inv_cancel_left₀ hpos.ne']
    exact (hL φ).1
  have h_2 (φ : StrongDual ℝ X) : cost (R φ) ≤ ‖φ‖ := by
    dsimp only [R]
    rw [LinearMap.smul_apply, cost_smul (inv_nonneg.mpr hpos.le),
      inv_mul_le_iff₀ hpos]
    exact (hL φ).2
  obtain ⟨q⟩ := presentation_of_dual hpos.le R h_1 h_2
  let a : Fin m → X := fun i => q.T (Pi.single i 1)
  have hc (z : Cube m) : (∑ i, z i • a i) = q.T z := by
    have hz : (∑ i, z i • (Pi.single i 1 : Cube m)) = z := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        simp [Pi.single_eq_of_ne (Ne.symm hi)]
      · simp
    simp only [a, ← map_smul, ← map_sum, hz]
  refine ⟨m, a, ?_, ?_, ?_⟩
  · intro φ hφ
    ext x
    obtain ⟨z, rfl, _⟩ := q.lift x
    rw [← hc]
    simp [map_sum, hφ]
  · intro z
    rw [hc]
    exact q.contract z
  · intro x
    obtain ⟨z, hz, hbound⟩ := q.lift x
    exact ⟨z, (hc z).trans hz, hbound⟩

end DualExt
