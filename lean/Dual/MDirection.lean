import Dual.GeoDefs

noncomputable section
namespace DualExt

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {m : ℕ} {a : Fin m → X} {c : Fin m → ℝ}

omit [FiniteDimensional ℝ X] in
private lemma sum_inv_weight (a : Fin m → X) (hc : ∀ i, 0 < c i)
    (hs : ∑ i, c i ≤ 2 * (Module.finrank ℝ X : ℝ)) (φ : StrongDual ℝ X) :
    (∑ i, 1 / weight a c φ i) ≤ 2 * (Module.finrank ℝ X : ℝ) + energy a c φ := by
  apply le_trans _ (add_le_add_left hs (energy a c φ))
  unfold energy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hi := hc i
  unfold weight
  rw [one_div, inv_div]
  exact le_of_eq (by field_simp)

lemma M_direction (ha : Total a) (hc : ∀ i, 0 < c i)
    (hs : ∑ i, c i ≤ 2 * (Module.finrank ℝ X : ℝ))
    (φ : StrongDual ℝ X) (z : Fin m → ℝ) :
    (M a c φ).inverse (∑ i, z i • a i) (∑ i, z i • a i) ≤
      ‖z‖^2 * (2 * (Module.finrank ℝ X : ℝ) + energy a c φ) := by
  apply (B_bound ha (weight_pos a hc φ) z).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_inv_weight a hc hs φ) (sq_nonneg ‖z‖))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_div_assoc, mul_one]
  apply div_le_div_of_nonneg_right _ (weight_pos a hc φ i).le
  have hi := norm_le_pi_norm z i
  rw [Real.norm_eq_abs] at hi
  exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hi 2)

private lemma inv_row (ha : Total a) {p : Fin m → ℝ} (hp : ∀ i, 0 < p i)
    (j : Fin m) (w : ℝ) :
    (∑ i, p i * ((p j * (B a p).inverse (a i) (a j)) ^ 2 / w)) =
      (p j)^2 * (B a p).inverse (a j) (a j) / w := by
  rw [B_inv_quad ha hp (a j), Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [B_inv_symm ha hp (a i) (a j)]
  ring

lemma M_trace (ha : Total a) (hc : ∀ i, 0 < c i)
    (hs : ∑ i, c i ≤ 2 * (Module.finrank ℝ X : ℝ))
    (hr : ∀ i, (B a (fun j => 1 / c j)).inverse (a i) (a i) ≤ (c i)^2)
    (φ : StrongDual ℝ X) :
    (∑ i, (1 / c i) * (M a c φ).inverse (a i) (a i)) ≤
      2 * (Module.finrank ℝ X : ℝ) + energy a c φ := by
  let p : Fin m → ℝ := fun i => 1 / c i
  have hp (i : Fin m) : 0 < p i := one_div_pos.mpr (hc i)
  let r : Fin m → Fin m → ℝ := fun i j => p j * (B a p).inverse (a i) (a j)
  have hrep (i : Fin m) : (∑ j, r i j • a j) = a i := by
    unfold r
    rw [← B_apply, (B_invertible ha hp).self_apply_inverse]
  have hrow (i : Fin m) :
      (M a c φ).inverse (a i) (a i) ≤ ∑ j, (r i j)^2 / weight a c φ j := by
    have h := B_bound ha (weight_pos a hc φ) (r i)
    rw [hrep i] at h
    exact h
  calc
    _ ≤ ∑ i, p i * (∑ j, (r i j)^2 / weight a c φ j) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hp i).le
    _ ≤ ∑ j, 1 / weight a c φ j := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro j _
      unfold r
      rw [inv_row ha hp j]
      apply div_le_div_of_nonneg_right _ (weight_pos a hc φ j).le
      have hj := hc j
      calc
        _ ≤ (p j)^2 * (c j)^2 := mul_le_mul_of_nonneg_left (hr j) (sq_nonneg _)
        _ = 1 := by unfold p; field_simp
    _ ≤ _ := sum_inv_weight a hc hs φ

end DualExt
