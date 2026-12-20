import Dual.Transport

/-! The potential goes to infinity at the boundary of the image. -/
noncomputable section
namespace DualExt

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {m : ℕ} {a : Fin m → X} {c : Fin m → ℝ}

theorem compact_sublevel (ha : Total a) (hc : ∀ i, 0 < c i) (r : ℝ) :
    IsCompact {x ∈ Set.range (T a c) | W a c x ≤ r} := by
  let E : StrongDual ℝ X →ₗ[ℝ] (Fin m → ℝ) := {
    toFun := fun φ i ↦ φ (a i) / c i
    map_add' := by intro φ ψ; ext i; simp [add_div]
    map_smul' := by intro t φ; ext i; simp [mul_div_assoc] }
  have hinj : Function.Injective E := by
    intro φ ψ he
    apply sub_eq_zero.mp
    apply ha
    intro i
    change φ (a i) - ψ (a i) = 0
    have he' : φ (a i) / c i = ψ (a i) / c i := congrFun he i
    exact sub_eq_zero.mpr ((div_left_inj' (hc i).ne').mp he')
  have he := LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let R (i : Fin m) := Real.sqrt (Real.exp (r / (c i / 2)))
  let box := {z : Fin m → ℝ | ∀ i, z i ∈ Set.Icc (-(R i)) (R i)}
  have hbox : IsCompact box := isCompact_pi_infinite
    (s := fun i ↦ Set.Icc (-(R i)) (R i)) (fun _ ↦ isCompact_Icc)
  let S := {φ : StrongDual ℝ X | W a c (T a c φ) ≤ r}
  have hclosed : IsClosed S := by
    have hcont : Continuous (fun φ ↦ W a c (T a c φ)) := by
      apply continuous_iff_continuousAt.mpr
      intro φ
      exact (hasFDerivAt_W ha hc (Set.mem_range_self φ)).continuousAt.comp
        ((contDiff_T a c).continuous.continuousAt)
    exact isClosed_le hcont continuous_const
  have hbound : S ⊆ E ⁻¹' box := by
    intro φ hφ i
    have hs : W a c (T a c φ) ≤ r := hφ
    unfold W at hs
    rw [invT_T ha hc] at hs
    have hpos (j : Fin m) : 0 ≤ c j / 2 * Real.log (1 + (φ (a j) / c j)^2) :=
      mul_nonneg (div_nonneg (hc j).le (by norm_num))
        (Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _)))
    have hi := (Finset.single_le_sum (fun j _ ↦ hpos j) (Finset.mem_univ i)).trans hs
    have hci : 0 < c i / 2 := half_pos (hc i)
    have hl : Real.log (1 + (φ (a i) / c i)^2) ≤ r / (c i / 2) := by
      rw [le_div_iff₀ hci, mul_comm]
      exact hi
    have hsq := (Real.log_le_iff_le_exp (by positivity :
      0 < 1 + (φ (a i) / c i)^2)).mp hl
    change φ (a i) / c i ∈ Set.Icc (-(R i)) (R i)
    exact abs_le.mp (Real.abs_le_sqrt ((le_add_of_nonneg_left zero_le_one).trans hsq))
  have him := ((he.isCompact_preimage hbox).of_isClosed_subset hclosed hbound).image
    (contDiff_T a c).continuous
  have hs : T a c '' S = {x ∈ Set.range (T a c) | W a c x ≤ r} := by
    ext x
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      exact ⟨Set.mem_range_self _, hφ⟩
    · rintro ⟨⟨φ, rfl⟩, hφ⟩
      exact ⟨φ, hφ, rfl⟩
  rw [← hs]
  exact him

end DualExt

