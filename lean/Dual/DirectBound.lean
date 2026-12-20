import Dual.Budget
import Dual.GeoCutoff
import Dual.Weights
import Dual.MDirection
import Dual.Translate

noncomputable section
open MeasureTheory
namespace DualExt

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {m : ℕ} {a : Fin m → X} {c : Fin m → ℝ}

omit [FiniteDimensional ℝ X] in
private theorem transport_support (c : Fin m → ℝ)
    (hu : ∀ z : Cube m, ‖∑ i, z i • a i‖ ≤ ‖z‖)
    {x : X} (hx : x ∈ Set.range (T a c)) : ‖x‖ ≤ 2 := by
  obtain ⟨φ, rfl⟩ := hx
  apply (hu (fun i ↦ Real.arctan (φ (a i) / c i))).trans
  rw [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  have hp := Real.pi_lt_four
  constructor
  · exact le_trans (by linarith only [hp]) (Real.neg_pi_div_two_lt_arctan _).le
  · exact le_trans (Real.arctan_lt_pi_div_two _).le (by linarith only [hp])

omit [FiniteDimensional ℝ X] in
private theorem energy_eq (a : Fin m → X) (c : Fin m → ℝ) (φ : StrongDual ℝ X) :
    energy a c φ = ∑ i, (1 / c i) * (φ (a i)) ^ 2 := by
  unfold energy
  exact Finset.sum_congr rfl fun i _ ↦ by rw [one_div, div_eq_inv_mul]

variable [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]

theorem hasDirectDensity {D : ℝ} (hn : 0 < Module.finrank ℝ X) (hD : 1 ≤ D)
    (ha : Total a) (hu : ∀ z : Cube m, ‖∑ i, z i • a i‖ ≤ ‖z‖)
    (hl : ∀ x : X, ∃ z : Cube m, ∑ i, z i • a i = x ∧ ‖z‖ ≤ D * ‖x‖) :
    Nonempty (Density X μ (4 * D * Real.sqrt (Module.finrank ℝ X))) := by
  obtain ⟨c, hc, hs, hr⟩ := exists_weights ha hn
  let d := geoCutoff ha hc hn
  have hpos : 0 < ∫ x, d.P x ∂μ :=
    d.contP.integral_pos_of_hasCompactSupport_nonneg_nonzero d.compactP d.P_nonneg
      (show d.P 0 ≠ 0 by rw [d.P_zero]; norm_num)
  have hsupp (x : X) (hx : d.P x ≠ 0) : ‖x‖ ≤ 2 :=
    transport_support c hu (d.supportP (subset_tsupport d.P hx))
  refine ⟨density_of_derivative μ d.P d.diffP d.compactP d.P_nonneg hsupp hpos ?_⟩
  intro v
  by_cases hv : v = 0
  · subst v
    simp
  obtain ⟨z, hz, hz'⟩ := hl v
  have hnpos : 0 < D * ‖v‖ := mul_pos (zero_lt_one.trans_le hD) (norm_pos_iff.mpr hv)
  let E (x : X) := energy a c (invT a c x)
  have hv' (x : X) :
      d.L x v v ≤ (D * ‖v‖)^2 * (2 * (Module.finrank ℝ X : ℝ) + E x) := by
    have he : 0 ≤ E x :=
      Finset.sum_nonneg (fun i _ ↦ div_nonneg (sq_nonneg _) (hc i).le)
    have h := M_direction ha hc hs (invT a c x) z
    rw [hz] at h
    exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz' 2)
      (add_nonneg (by positivity) he))
  have h := d.direction_estimate μ a (fun i ↦ 1 / c i) E v (D * ‖v‖) hnpos
    (fun x ↦ energy_eq a c (invT a c x))
    (fun x ↦ two_mul_W_le_energy (a := a) hc x)
    (fun x ↦ M_trace ha hc hs hr (invT a c x)) hv'
  exact h.trans_eq (by ring)

end DualExt

