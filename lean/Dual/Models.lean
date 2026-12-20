import Dual.Definitions

/-! Relate the formal presentation and the ambient-representative convention
to the equivalent statements directly in terms of closed balls and subsets. -/

noncomputable section
open Metric
namespace DualExt
universe u v

variable {X : Type u} [NormedAddCommGroup X]

theorem extensionCosts_iff {K : ℝ} :
    K ∈ extensionCosts.{u,v} X ↔
    1 ≤ K ∧ ∀ (Z : Type v) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
      (A : Set X) (f : A → Z), (∀ x y : A, dist (f x) (f y) ≤ dist x y) →
      ∃ F : X → Z, (∀ x : A, F x = f x) ∧ ∀ x y, dist (F x) (F y) ≤ K * dist x y := by
  classical
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro Z _ _ _ A f hf
    let g : X → Z := fun x => if hx : x ∈ A then f ⟨x, hx⟩ else 0
    have hg (x : A) : g x = f x := by simp [g, x.property]
    have hshort : Short A g := by
      intro x hx y hy
      simp only [g, dif_pos hx, dif_pos hy]
      exact hf ⟨x,hx⟩ ⟨y,hy⟩
    obtain ⟨F, he, hF⟩ := h.2 Z A g hshort
    exact ⟨F, fun x => (he x.property).trans (hg x), hF⟩
  · intro h
    refine ⟨h.1, ?_⟩
    intro Z _ _ _ A f hf
    obtain ⟨F, he, hF⟩ := h.2 Z A (fun x => f x) (fun x y => hf _ x.property _ y.property)
    exact ⟨F, fun x hx => he ⟨x,hx⟩, hF⟩

variable [NormedSpace ℝ X] {m : ℕ}

theorem presentation_of_ball_image (T : Cube m →ₗ[ℝ] X)
    (h : T '' closedBall 0 1 = closedBall 0 1) :
    Nonempty (Presentation X m 1) := by
  refine ⟨⟨T.toContinuousLinearMap, ?_, ?_⟩⟩
  · intro u
    change ‖T u‖ ≤ ‖u‖
    by_cases hu : u = 0
    · simp [hu]
    have ht : T (‖u‖⁻¹ • u) ∈ closedBall (0 : X) 1 :=
      h ▸ Set.mem_image_of_mem T (inv_norm_smul_mem_unitClosedBall u)
    rw [mem_closedBall_zero_iff, map_smul, norm_smul_of_nonneg
      (inv_nonneg.mpr (norm_nonneg _)), inv_mul_le_iff₀ (norm_pos_iff.mpr hu), mul_one] at ht
    exact ht
  · intro x
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx], by simp [hx]⟩
    have hs := inv_norm_smul_mem_unitClosedBall x
    rw [← h] at hs
    obtain ⟨u, hu, he⟩ := hs
    refine ⟨‖x‖ • u, ?_, ?_⟩
    · change T (‖x‖ • u) = x
      rw [map_smul, he, smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)]
    · rw [norm_smul_of_nonneg (norm_nonneg _), one_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hu)

end DualExt
