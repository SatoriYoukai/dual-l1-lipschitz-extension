import Dual.BForm

noncomputable section
namespace DualExt

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {m : ℕ}

def weight (a : Fin m → X) (c : Fin m → ℝ) (φ : StrongDual ℝ X) (i : Fin m) : ℝ :=
  (1 / c i) / (1 + (φ (a i) / c i)^2)

def M (a : Fin m → X) (c : Fin m → ℝ) (φ : StrongDual ℝ X) : StrongDual ℝ X →L[ℝ] X :=
  B a (weight a c φ)

def T (a : Fin m → X) (c : Fin m → ℝ) (φ : StrongDual ℝ X) : X :=
  ∑ i, Real.arctan (φ (a i) / c i) • a i

def invT (a : Fin m → X) (c : Fin m → ℝ) : X → StrongDual ℝ X :=
  Function.invFun (T a c)

def W (a : Fin m → X) (c : Fin m → ℝ) (x : X) : ℝ :=
  ∑ i, c i / 2 * Real.log (1 + (invT a c x (a i) / c i)^2)

def energy (a : Fin m → X) (c : Fin m → ℝ) (φ : StrongDual ℝ X) : ℝ :=
  ∑ i, (φ (a i))^2 / c i

variable {a : Fin m → X} {c : Fin m → ℝ}

omit [FiniteDimensional ℝ X] in
lemma weight_pos (a : Fin m → X) (hc : ∀ i, 0 < c i) (φ : StrongDual ℝ X) :
    ∀ i, 0 < weight a c φ i := by
  intro i
  unfold weight
  have := hc i
  positivity

lemma M_invertible (ha : Total a) (hc : ∀ i, 0 < c i) (φ : StrongDual ℝ X) :
    (M a c φ).IsInvertible := B_invertible ha (weight_pos a hc φ)

end DualExt

