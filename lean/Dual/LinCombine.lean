import Dual.LinDefs
import Dual.LinInput

/-!
# Finite linearization from smoothing and simultaneous derivative averages

A finite net is used only for the lower bound. The upper bound is valid
on the whole space, including directions not represented in the net.
-/
noncomputable section
open Metric
namespace DualExt
namespace Linearize

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {m n : ℕ}

def stack (L : Fin n → E →ₗ[ℝ] Cube m) : E →ₗ[ℝ] Cube (n * m) where
  toFun x i := L (finProdFinEquiv.symm i).1 x (finProdFinEquiv.symm i).2
  map_add' := by intro x y; ext i; simp only [map_add, Pi.add_apply]
  map_smul' := by intro r x; ext i; simp only [map_smul, Pi.smul_apply, RingHom.id_apply]

lemma stack_cost (L : Fin n → E →ₗ[ℝ] Cube m) (x : E) :
    cost (stack L x) = ∑ i, cost (L i x) := by
  let g : Fin n × Fin m → ℝ := fun k ↦ |L k.1 x k.2|
  exact (finProdFinEquiv.symm.sum_comp g).trans (Fintype.sum_prod_type g)

lemma cost_add_bound (a b : Cube n) : cost (a + b) ≤ cost a + cost b := by
  rw [cost, cost, cost, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ abs_add_le _ _

def IsNet (S : Finset E) (D : ℝ) : Prop :=
  (∀ v ∈ S, ‖v‖ = 1) ∧ ∀ x : E, ‖x‖ = 1 → ∃ v ∈ S, dist v x < 1 / (8 * D)

lemma exists_net [FiniteDimensional ℝ E] {D : ℝ} (hD : 0 < D) :
    ∃ S : Finset E, IsNet S D := by
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨T, hT, ht, hcover⟩ := (isCompact_sphere (0 : E) 1).finite_cover_balls
    (show 0 < 1 / (8 * D) by positivity)
  refine ⟨ht.toFinset, ?_, ?_⟩
  · intro v hv
    simpa only [mem_sphere, dist_zero_right] using hT (ht.mem_toFinset.mp hv)
  · intro x hx
    have h : x ∈ sphere (0 : E) 1 := by simpa only [mem_sphere, dist_zero_right] using hx
    obtain ⟨v, hv, hvx⟩ := Set.mem_iUnion₂.mp (hcover h)
    exact ⟨v, ht.mem_toFinset.mpr hv, by rw [dist_comm]; exact mem_ball.mp hvx⟩

lemma extend_lower {D : ℝ} (hD : 0 < D) {S : Finset E} (hS : IsNet S D)
    (L : E →ₗ[ℝ] Cube n) (hhi : ∀ x, cost (L x) ≤ 2 * D * ‖x‖)
    (hlo : ∀ v ∈ S, 3 / 2 ≤ cost (L v)) : ∀ x, ‖x‖ ≤ cost (L x) := by
  have hu (x : E) (hx : ‖x‖ = 1) : 1 ≤ cost (L x) := by
    obtain ⟨v, hv, hd⟩ := hS.2 x hx
    rw [dist_eq_norm, lt_div_iff₀ (by positivity : 0 < 8 * D)] at hd
    have h := cost_add_bound (L (v - x)) (L x)
    rw [← map_add, sub_add_cancel] at h
    linarith only [hlo v hv, h, hhi (v - x), hd]
  intro x
  by_cases hx : x = 0
  · rw [hx, norm_zero]
    exact cost_nonneg _
  have hpos := norm_pos_iff.mpr hx
  have h := hu (‖x‖⁻¹ • x) (by
    rw [norm_smul_of_nonneg (by positivity), inv_mul_cancel₀ hpos.ne'])
  rw [map_smul, cost_smul (by positivity), le_inv_mul_iff₀ hpos, mul_one] at h
  exact h

lemma assemble (hd : DiscreteInput) {D s : ℝ} (hD : 0 < D) (hs : 0 < s)
    {S : Finset E} (hS : IsNet S D) (hn : 0 < n) (F : Fin n → E →ₗ[ℝ] LOne)
    (hhi : ∀ j v, ‖F j v‖ ≤ D * s * ‖v‖)
    (hlo : ∀ v ∈ S, 9 / 10 * s * (n : ℝ) ≤ ∑ j, ‖F j v‖) :
    ∃ (N : ℕ) (L : E →ₗ[ℝ] Cube N),
      ∀ v, ‖v‖ ≤ cost (L v) ∧ cost (L v) ≤ 2 * D * ‖v‖ := by
  classical
  let R := (Finset.univ ×ˢ S).image (fun p : Fin n × E ↦ F p.1 p.2)
  obtain ⟨m, P, hP, hlow⟩ := hd R
  let B : Fin n → E →ₗ[ℝ] Cube m := fun j ↦ P.comp (F j)
  have hc : 0 < s * (n : ℝ) := by positivity
  let L := (s * (n : ℝ))⁻¹ • (2 : ℝ) • stack B
  have he (v : E) : cost (L v) =
      (s * (n : ℝ))⁻¹ * (2 * ∑ j, cost (P (F j v))) := by
    dsimp only [L]
    rw [LinearMap.smul_apply, LinearMap.smul_apply, cost_smul (by positivity),
      cost_smul (by norm_num : (0 : ℝ) ≤ 2), stack_cost]
    rfl
  have hu (v : E) : cost (L v) ≤ 2 * D * ‖v‖ := by
    rw [he, inv_mul_le_iff₀ hc]
    have hu' : (∑ j, cost (P (F j v))) ≤ ∑ _j : Fin n, D * s * ‖v‖ :=
      Finset.sum_le_sum fun j _ ↦ (hP _).trans (hhi j v)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hu'
    linarith only [hu']
  have hl (v : E) (hv : v ∈ S) : 3 / 2 ≤ cost (L v) := by
    rw [he, le_inv_mul_iff₀ hc]
    have h : 9 / 10 * (∑ j, ‖F j v‖) ≤ ∑ j, cost (P (F j v)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ hlow _ ?_
      exact Finset.mem_image.mpr ⟨(j, v), Finset.mem_product.mpr ⟨Finset.mem_univ j, hv⟩, rfl⟩
    linarith only [hlo v hv, h, hc]
  exact ⟨_, L, fun v ↦ ⟨extend_lower hD hS L hu hl v, hu v⟩⟩

lemma combine [FiniteDimensional ℝ E] (hsm : SmoothInput E)
    (ha : AverageInput E) (hd : DiscreteInput) (f : E → LOne)
    {D s : ℝ} (hD : 1 ≤ D) (hs : 0 < s)
    (h : ∀ x y, s * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ D * s * dist x y) :
    ∃ (N : ℕ) (L : E →ₗ[ℝ] Cube N),
      ∀ v, ‖v‖ ≤ cost (L v) ∧ cost (L v) ≤ 2 * D * ‖v‖ := by
  have hD' := zero_lt_one.trans_le hD
  obtain ⟨G, hG, hclose, hderiv⟩ := hsm D s hD hs f fun x y ↦ (h x y).2
  obtain ⟨S, hS⟩ := exists_net (E := E) hD'
  have hl (v : E) (hv : v ∈ S) (x : E) : 19 / 20 * s ≤ dist (G (x + v)) (G x) := by
    have h1 := (h (x + v) x).1
    have hx : dist (x + v) x = 1 := by
      rw [dist_eq_norm, add_sub_cancel_left, hS.1 v hv]
    rw [hx] at h1
    have ht := dist_triangle4 (f (x + v)) (G (x + v)) (G x) (f x)
    rw [dist_comm (f (x + v)) (G (x + v))] at ht
    linarith only [ht, h1, hclose (x + v), hclose x]
  obtain ⟨n, hn, y, hy⟩ := ha s hs G hG S hS.1 hl
  exact assemble hd hD' hs hS hn (fun j ↦ (fderiv ℝ G (y j)).toLinearMap)
    (fun j ↦ hderiv (y j)) hy

end Linearize

theorem linearization_of_inputs (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hsm : SmoothInput (StrongDual ℝ X)) (ha : AverageInput (StrongDual ℝ X))
    (hd : DiscreteInput) : Linearization X := by
  rintro D ⟨hD, f, s, hs, h⟩
  exact Linearize.combine hsm ha hd f hD hs h

end DualExt
