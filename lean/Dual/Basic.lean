import Mathlib
noncomputable section
open MeasureTheory Metric
namespace DualExt
abbrev Cube (m : ℕ) := Fin m → ℝ

structure Kernel (m : ℕ) (K : ℝ) where
  p : Cube m → ℝ
  cont : Continuous p
  nonneg : ∀ u, 0 ≤ p u
  supp : ∀ u, p u ≠ 0 → ‖u‖ ≤ 1
  mass : (∫ u, p u) = 1
  shift : ∀ v : Cube m, (∫ u, |p (u - v) - p u|) ≤ K * ‖v‖

variable {X : Type*} [NormedAddCommGroup X]
variable {Z : Type*} [NormedAddCommGroup Z]

def Short (A : Set X) (f : X → Z) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, dist (f x) (f y) ≤ dist x y

def Extends (A : Set X) (f : X → Z) (K : ℝ) : Prop :=
  ∃ F : X → Z, Set.EqOn F f A ∧ ∀ x y, dist (F x) (F y) ≤ K * dist x y

structure Near [MeasurableSpace X] (A : Set X) (f : X → Z) where
  b : X → Z
  meas : StronglyMeasurable b
  eqOn : Set.EqOn b f A
  bound : ∀ x y, dist (b x) (b y) ≤ 2 * infDist x A + dist x y + 2 * infDist y A

structure Smooth (A : Set X) (b : X → Z) (K : ℝ) where
  F : ℝ → X → Z
  close : ∀ r : ℝ, 0 < r → ∀ x, infDist x A ≤ 4 * r → dist (F r x) (b x) ≤ 20 * r
  lip : ∀ r : ℝ, 0 < r → ∀ x y, infDist x A ≤ 4 * r → dist x y ≤ r →
    dist (F r x) (F r y) ≤ 25 * K * dist x y

structure Presentation (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (m : ℕ) (D : ℝ) where
  T : Cube m →L[ℝ] X
  contract : ∀ u, ‖T u‖ ≤ ‖u‖
  lift : ∀ x : X, ∃ u : Cube m, T u = x ∧ ‖u‖ ≤ D * ‖x‖

end DualExt

