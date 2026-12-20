import Mathlib

noncomputable section
namespace DualExt

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}

/-- The given generators separate the points of the continuous dual. -/
def Total (a : Fin m → X) : Prop :=
  ∀ φ : StrongDual ℝ X, (∀ i, φ (a i) = 0) → φ = 0

/-- Weighted sum of the rank-one maps from the continuous dual to X. -/
def B (a : Fin m → X) (d : Fin m → ℝ) : StrongDual ℝ X →L[ℝ] X :=
  ∑ i, (d i • ContinuousLinearMap.apply ℝ ℝ (a i)).smulRight (a i)

lemma B_apply (a : Fin m → X) (d : Fin m → ℝ) (φ : StrongDual ℝ X) :
    B a d φ = ∑ i, (d i * φ (a i)) • a i := by
  simp [B, _root_.sum_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]

lemma B_pair (a : Fin m → X) (d : Fin m → ℝ) (φ ψ : StrongDual ℝ X) :
    φ (B a d ψ) = ∑ i, d i * ψ (a i) * φ (a i) := by
  simp only [B_apply, map_sum, map_smul, smul_eq_mul]

lemma B_symm (a : Fin m → X) (d : Fin m → ℝ) (φ ψ : StrongDual ℝ X) :
    φ (B a d ψ) = ψ (B a d φ) := by
  rw [B_pair, B_pair]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma B_quad (a : Fin m → X) (d : Fin m → ℝ) (φ : StrongDual ℝ X) :
    φ (B a d φ) = ∑ i, d i * (φ (a i)) ^ 2 := by
  simp only [B_pair, pow_two, mul_assoc]

variable {a : Fin m → X} {d : Fin m → ℝ}

lemma B_injective (ha : Total a) (hd : ∀ i, 0 < d i) : Function.Injective (B a d) := by
  intro φ ψ h
  apply sub_eq_zero.mp
  apply ha
  have hz : ∑ i, d i * ((φ - ψ) (a i)) ^ 2 = 0 := by
    rw [← B_quad, map_sub, h, sub_self, map_zero]
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ d i * ((φ - ψ) (a i)) ^ 2 :=
    fun i _ => mul_nonneg (hd i).le (sq_nonneg _)
  intro i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz i (Finset.mem_univ _)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hi).resolve_left (hd i).ne')

variable [FiniteDimensional ℝ X]

lemma B_invertible (ha : Total a) (hd : ∀ i, 0 < d i) : (B a d).IsInvertible := by
  let J : Module.Dual ℝ X ≃ₗ[ℝ] StrongDual ℝ X := LinearMap.toContinuousLinearMap
  have he : Module.finrank ℝ (StrongDual ℝ X) = Module.finrank ℝ X :=
    J.finrank_eq.symm.trans Subspace.dual_finrank_eq
  let e := (B a d).toLinearMap.linearEquivOfInjective (B_injective ha hd) he
  exact ⟨e.toContinuousLinearEquiv, by ext φ; rfl⟩

lemma B_inv_symm (ha : Total a) (hd : ∀ i, 0 < d i) (x y : X) :
    (B a d).inverse x y = (B a d).inverse y x := by
  have hi := B_invertible ha hd
  have h := B_symm a d ((B a d).inverse x) ((B a d).inverse y)
  rw [hi.self_apply_inverse, hi.self_apply_inverse] at h
  exact h

lemma B_inv_quad (ha : Total a) (hd : ∀ i, 0 < d i) (x : X) :
    (B a d).inverse x x = ∑ i, d i * ((B a d).inverse x (a i)) ^ 2 := by
  rw [← B_quad, (B_invertible ha hd).self_apply_inverse]

/-- Weighted Young inequality, applied coefficient by coefficient. -/
lemma B_bound (ha : Total a) (hd : ∀ i, 0 < d i) (r : Fin m → ℝ) :
    (B a d).inverse (∑ i, r i • a i) (∑ i, r i • a i) ≤ ∑ i, (r i)^2 / d i := by
  let x := ∑ i, r i • a i
  let φ := (B a d).inverse x
  have h : 2 * (∑ i, r i * φ (a i)) ≤
      (∑ i, (r i)^2 / d i) + ∑ i, d i * (φ (a i))^2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← sub_le_iff_le_add, le_div_iff₀ (hd i)]
    nlinarith [sq_nonneg (r i - d i * φ (a i))]
  have he : φ x = ∑ i, r i * φ (a i) := by
    change φ (∑ i, r i • a i) = _
    simp only [map_sum, map_smul, smul_eq_mul]
  have hq : φ x = ∑ i, d i * (φ (a i))^2 := B_inv_quad ha hd x
  rw [← he, ← hq] at h
  change φ x ≤ _
  linarith

end DualExt
