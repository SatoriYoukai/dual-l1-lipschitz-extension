import Dual.Cutoff
import Dual.Transport
import Dual.Sublevel

noncomputable section
namespace DualExt

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {m n : ℕ} {a : Fin m → X} {c : Fin m → ℝ}

/-- The potential in the arctangent coordinates has compact sublevel sets
and its derivatives on the open image are given by the inverse map. -/
def geoCutoff (ha : Total a) (hc : ∀ i, 0 < c i) (hn : 0 < n) : CutoffData X n where
  U := Set.range (T a c)
  W := W a c
  φ := invT a c
  L := fun x => (M a c (invT a c x)).inverse
  hn := hn
  op := isOpen_range_T ha hc
  zero_mem := zero_mem_range_T a c
  zero_W := W_zero ha hc
  nonneg_W := W_nonneg a hc
  compact := compact_sublevel ha hc n
  derivW := fun _ hx => hasFDerivAt_W ha hc hx
  derivφ := fun _ hx => hasFDerivAt_invT ha hc hx
  contL := fun _ hx => continuousAt_invM ha hc hx

end DualExt

