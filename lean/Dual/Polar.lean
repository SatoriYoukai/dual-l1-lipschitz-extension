import Dual.Basic

/-! A normalized linear ℓ₁ embedding of X* yields a contractive quotient of ℓ∞.
The choice of a lift is made independently for every x. -/
noncomputable section
open Metric
namespace DualExt

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {m : ℕ}

def cost (a : Cube m) : ℝ := ∑ i, |a i|

theorem cost_nonneg (a : Cube m) : 0 ≤ cost a := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem cost_smul {r : ℝ} (hr : 0 ≤ r) (a : Cube m) :
    cost (r • a) = r * cost a := by
  simp only [cost, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hr, Finset.mul_sum]

private theorem representation (L : StrongDual ℝ X →ₗ[ℝ] Cube m) :
    ∃ T : Cube m →L[ℝ] X, ∀ (u : Cube m) (φ : StrongDual ℝ X),
      φ (T u) = ∑ i, u i * L φ i := by
  let J : Module.Dual ℝ X ≃ₗ[ℝ] StrongDual ℝ X := LinearMap.toContinuousLinearMap
  let P : Fin m → Cube m →ₗ[ℝ] ℝ := fun i => LinearMap.proj i
  let B : Fin m → Module.Dual ℝ (Module.Dual ℝ X) :=
    fun i => (P i).comp (L.comp J.toLinearMap)
  let v : Fin m → X := fun i => (Module.evalEquiv ℝ X).symm (B i)
  have hv (i : Fin m) (φ : StrongDual ℝ X) : φ (v i) = L φ i := by
    have he := Module.apply_evalEquiv_symm_apply ℝ X φ.toLinearMap (B i)
    exact he
  let T : Cube m →ₗ[ℝ] X := {
    toFun := fun u => ∑ i, u i • v i
    map_add' := by intros; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := by intros; simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum,
      smul_assoc] }
  refine ⟨T.toContinuousLinearMap, ?_⟩
  intro u φ
  change φ (∑ i, u i • v i) = _
  simp only [map_sum, map_smul, smul_eq_mul, hv]

private theorem cost_attained (a : Cube m) (r : ℝ) (hr : 0 ≤ r) :
    ∃ u ∈ closedBall (0 : Cube m) r, (∑ i, u i * a i) = r * cost a := by
  let u : Cube m := fun i => if 0 ≤ a i then r else -r
  refine ⟨u, ?_, ?_⟩
  · rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr]
    intro i
    dsimp [u]
    split <;> simp [abs_of_nonneg hr]
  · rw [cost, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : 0 ≤ a i
    · simp [u, h, abs_of_nonneg h]
    · simp [u, h, abs_of_neg (lt_of_not_ge h)]
theorem presentation_of_dual {D : ℝ} (hD : 0 ≤ D)
    (L : StrongDual ℝ X →ₗ[ℝ] Cube m)
    (hlo : ∀ φ, ‖φ‖ ≤ D * cost (L φ))
    (hhi : ∀ φ, cost (L φ) ≤ ‖φ‖) :
    Nonempty (Presentation X m D) := by
  obtain ⟨T, hT⟩ := representation L
  refine ⟨⟨T, ?_, ?_⟩⟩
  · intro u
    refine NormedSpace.norm_le_dual_bound ℝ (T u) (norm_nonneg u) ?_
    intro φ
    rw [hT]
    calc
      _ ≤ ∑ i, ‖u i * L φ i‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖u‖ * |L φ i| := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [norm_mul, Real.norm_eq_abs (L φ i)]
        exact mul_le_mul_of_nonneg_right (norm_le_pi_norm u i) (abs_nonneg _)
      _ = ‖u‖ * cost (L φ) := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hhi φ) (norm_nonneg _)
  · intro x
    let r := D * ‖x‖
    have hr : 0 ≤ r := mul_nonneg hD (norm_nonneg x)
    let S := closedBall (0 : Cube m) r
    have hc : Convex ℝ (T '' S) := (convex_closedBall (0 : Cube m) r).linear_image T.toLinearMap
    have hcl : IsClosed (T '' S) := ((isCompact_closedBall _ _).image T.continuous).isClosed
    have hx : x ∈ T '' S := by
      by_contra hn
      obtain ⟨φ, c, hlt, ht⟩ := geometric_hahn_banach_closed_point hc hcl hn
      obtain ⟨u, hu, he⟩ := cost_attained (L φ) r hr
      have hh := hlt (T u) ⟨u, hu, rfl⟩
      rw [hT, he] at hh
      have hx' : φ x ≤ r * cost (L φ) := calc
        φ x ≤ ‖φ x‖ := by simpa only [Real.norm_eq_abs] using le_abs_self (φ x)
        _ ≤ ‖φ‖ * ‖x‖ := φ.le_opNorm x
        _ ≤ (D * cost (L φ)) * ‖x‖ := mul_le_mul_of_nonneg_right (hlo φ) (norm_nonneg _)
        _ = _ := by dsimp [r]; ring
      exact (ht.trans_le hx').not_ge hh.le
    obtain ⟨u, hu, he⟩ := hx
    exact ⟨u, he, by simpa only [S, mem_closedBall, dist_zero_right] using hu⟩

end DualExt
