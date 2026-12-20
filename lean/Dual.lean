import Dual.Result

/-! A version with raw quantifiers. Each metric embedding gives an actual extension
at the stated constant. The infimum theorem is DualExt.dual_extension_bound. -/

noncomputable section
namespace DualExt
universe u v

theorem extend_from_dual_embedding {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] (hn : 0 < Module.finrank ℝ X)
    {D s : ℝ} (hD : 1 ≤ D) (hs : 0 < s) (φ : StrongDual ℝ X → LOne)
    (hφ : ∀ x y, s * dist x y ≤ dist (φ x) (φ y) ∧ dist (φ x) (φ y) ≤ D * s * dist x y)
    {Z : Type v} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (A : Set X) (f : A → Z) (hf : ∀ x y : A, dist (f x) (f y) ≤ dist x y) :
    ∃ F : X → Z, (∀ x : A, F x = f x) ∧
      ∀ x y, dist (F x) (F y) ≤ 16000 * Real.sqrt (Module.finrank ℝ X) * D * dist x y := by
  have hm : D ∈ distortions X := ⟨hD, φ, s, hs, hφ⟩
  exact (extensionCosts_iff.mp (admissible_of_embedding.{u,v} hn hm)).2 Z A f hf

end DualExt
