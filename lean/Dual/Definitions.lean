import Dual.Basic

noncomputable section
open MeasureTheory
namespace DualExt
universe u v

abbrev LOne := Lp ℝ 1 (volume : Measure (Set.Icc (0 : ℝ) 1))

variable (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Metric distortion on the continuous dual. No linearity requirement. -/
def distortions : Set ℝ :=
  {D | 1 ≤ D ∧ ∃ (φ : StrongDual ℝ X → LOne) (s : ℝ), 0 < s ∧
    ∀ x y, s * dist x y ≤ dist (φ x) (φ y) ∧ dist (φ x) (φ y) ≤ D * s * dist x y}

def distortion : ℝ := sInf (distortions X)

/-- Use an arbitrary ambient representative of each function on a subset.
The values of that representative off the subset play no role. -/
def extensionCosts (Y : Type u) [NormedAddCommGroup Y] : Set ℝ :=
  {K | 1 ≤ K ∧ ∀ (Z : Type v) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (A : Set Y) (f : Y → Z), Short A f → Extends A f K}

def modulus (Y : Type u) [NormedAddCommGroup Y] : ℝ :=
  sInf (extensionCosts.{u,v} Y)

theorem extensionCosts_bddBelow (Y : Type u) [NormedAddCommGroup Y] :
    BddBelow (extensionCosts.{u,v} Y) := ⟨1, fun _ h => h.1⟩

theorem distortions_bddBelow : BddBelow (distortions X) := ⟨1, fun _ h => h.1⟩

end DualExt
