import Dual.Core
import Dual.Coordinates
import Dual.DirectBound
import Dual.Existence

/-! # Dual L¹ distortion controls Lipschitz extension -/

noncomputable section
open MeasureTheory
namespace DualExt
universe u v

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- For each actual embedding the displayed extension constant is admissible. -/
theorem admissible_of_embedding {D : ℝ} (hn : 0 < Module.finrank ℝ X)
    (hD : D ∈ distortions X) :
    16000 * Real.sqrt (Module.finrank ℝ X) * D ∈ extensionCosts.{u,v} X := by
  obtain ⟨m, a, ha, hu, hl⟩ := coordinates hD
  borelize X
  let μ : Measure X := .addHaar
  let _ : μ.IsAddHaarMeasure := by dsimp [μ]; infer_instance
  have h2 : 1 ≤ 2 * D := by linarith only [hD.1]
  obtain ⟨d⟩ := hasDirectDensity μ hn h2 ha hu hl
  have hn' : (1 : ℝ) ≤ Module.finrank ℝ X :=
    by exact_mod_cast (show 1 ≤ Module.finrank ℝ X from hn)
  have hs : 1 ≤ Real.sqrt (Module.finrank ℝ X) := by simpa using Real.sqrt_le_sqrt hn'
  have hK : 1 ≤ 4 * (2 * D) * Real.sqrt (Module.finrank ℝ X) :=
    one_le_mul_of_one_le_of_one_le (by linarith only [h2]) hs
  rw [show 16000 * Real.sqrt (Module.finrank ℝ X) * D =
    2000 * (4 * (2 * D) * Real.sqrt (Module.finrank ℝ X)) by ring]
  exact density_extension hK d

theorem extensionCosts_nonempty (hn : 0 < Module.finrank ℝ X) :
    (extensionCosts.{u,v} X).Nonempty := by
  obtain ⟨D, hD⟩ := distortion_nonempty X
  exact ⟨_, admissible_of_embedding hn hD⟩

/-- Take the lower bound over all actual distortions. Neither infimum need be attained. -/
theorem dual_extension_bound (hn : 0 < Module.finrank ℝ X) :
    modulus.{u,v} X ≤ 16000 * distortion X * Real.sqrt (Module.finrank ℝ X) := by
  let M := 16000 * Real.sqrt (Module.finrank ℝ X)
  have hM : 0 < M := by unfold M; positivity
  have hle : modulus.{u,v} X / M ≤ distortion X := by
    refine le_csInf (distortion_nonempty X) ?_
    intro D hD
    rw [div_le_iff₀ hM, mul_comm]
    exact csInf_le (extensionCosts_bddBelow.{u,v} X) (admissible_of_embedding hn hD)
  calc
    _ ≤ distortion X * M := (div_le_iff₀ hM).mp hle
    _ = _ := by dsimp [M]; ring

theorem uniform_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      [FiniteDimensional ℝ Y], 0 < Module.finrank ℝ Y →
      modulus.{u,v} Y ≤ K * distortion Y * Real.sqrt (Module.finrank ℝ Y) :=
  ⟨16000, by norm_num, fun _ _ _ _ hn => dual_extension_bound hn⟩

end DualExt
