import Dual.Basic

noncomputable section
open MeasureTheory Filter Topology
namespace DualExt

/-- Local potential and derivatives. No regularity outside U is assumed. -/
structure CutoffData (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (n : ℕ) where
  U : Set X
  W : X → ℝ
  φ : X → StrongDual ℝ X
  L : X → X →L[ℝ] StrongDual ℝ X
  hn : 0 < n
  op : IsOpen U
  zero_mem : 0 ∈ U
  zero_W : W 0 = 0
  nonneg_W : ∀ x, 0 ≤ W x
  compact : IsCompact {x ∈ U | W x ≤ (n : ℝ)}
  derivW : ∀ x ∈ U, HasFDerivAt W (φ x) x
  derivφ : ∀ x ∈ U, HasFDerivAt φ (L x) x
  contL : ∀ x ∈ U, ContinuousAt L x

namespace CutoffData
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ} (d : CutoffData X n)

def raw (x : X) : ℝ := d.U.indicator (fun z => max (1 - d.W z / (n : ℝ)) 0) x
def P (x : X) : ℝ := d.raw x ^ (2 * n)
def Q (x : X) : ℝ := d.raw x ^ (2 * n - 1)


private lemma raw_eq {x : X} (hx : x ∈ d.U) :
    d.raw x = max (1 - d.W x / (n : ℝ)) 0 :=
  Set.indicator_of_mem hx _

private lemma raw_zero {x : X} (hx : x ∉ d.U) : d.raw x = 0 :=
  Set.indicator_of_notMem hx _

private lemma raw_pos_data {x : X} (hx : d.raw x ≠ 0) :
    x ∈ d.U ∧ d.W x ≤ (n : ℝ) ∧ d.raw x = 1 - d.W x / (n : ℝ) := by
  have hu : x ∈ d.U := by
    by_contra h
    exact hx (d.raw_zero h)
  have hn : (0 : ℝ) < n := by exact_mod_cast d.hn
  have h : 0 < 1 - d.W x / (n : ℝ) := by
    by_contra! h
    exact hx ((d.raw_eq hu).trans (max_eq_right h))
  have hw := (div_lt_iff₀ hn).mp (sub_pos.mp h)
  exact ⟨hu, by simpa only [one_mul] using hw.le, (d.raw_eq hu).trans (max_eq_left h.le)⟩

private lemma supp_pow {k : ℕ} (hk : k ≠ 0) :
    Function.support (fun x => d.raw x ^ k) ⊆ {x ∈ d.U | d.W x ≤ (n : ℝ)} := by
  intro x hx
  have hz : d.raw x ≠ 0 := by
    intro h
    exact hx (by simp [h, zero_pow hk])
  exact ⟨(d.raw_pos_data hz).1, (d.raw_pos_data hz).2.1⟩

private lemma supp_pow_U {k : ℕ} (hk : k ≠ 0) :
    tsupport (fun x => d.raw x ^ k) ⊆ d.U :=
  (closure_minimal (d.supp_pow hk) d.compact.isClosed).trans (fun _ hx => hx.1)

lemma supportP : tsupport d.P ⊆ d.U := d.supp_pow_U (k := 2*n) (by have := d.hn; omega)
lemma supportQ : tsupport d.Q ⊆ d.U := d.supp_pow_U (k := 2*n-1) (by have := d.hn; omega)

lemma compactP : HasCompactSupport d.P :=
  HasCompactSupport.of_support_subset_isCompact d.compact (d.supp_pow (k := 2*n) (by have := d.hn; omega))

lemma compactQ : HasCompactSupport d.Q :=
  HasCompactSupport.of_support_subset_isCompact d.compact (d.supp_pow (k := 2*n-1) (by have := d.hn; omega))

lemma P_zero : d.P 0 = 1 := by simp [P, d.raw_eq d.zero_mem, d.zero_W]

private lemma raw_nonneg (x : X) : 0 ≤ d.raw x := by
  by_cases hx : x ∈ d.U
  · rw [d.raw_eq hx]
    exact le_max_right _ _
  · exact (d.raw_zero hx).ge

lemma P_nonneg (x : X) : 0 ≤ d.P x := pow_nonneg (d.raw_nonneg x) _
lemma Q_nonneg (x : X) : 0 ≤ d.Q x := pow_nonneg (d.raw_nonneg x) _

private lemma P_factor (x : X) : d.P x = d.Q x * d.raw x := by
  unfold P Q
  rw [← pow_succ, Nat.sub_add_cancel (by have := d.hn; omega)]

lemma P_le_Q (x : X) : d.P x ≤ d.Q x := by
  rw [d.P_factor]
  apply mul_le_of_le_one_right (d.Q_nonneg x)
  by_cases hx : x ∈ d.U
  · rw [d.raw_eq hx]
    exact max_le (sub_le_self _ (div_nonneg (d.nonneg_W x) (Nat.cast_nonneg _))) zero_le_one
  · rw [d.raw_zero hx]
    exact zero_le_one

lemma relation (x : X) : (n : ℝ) * (d.Q x - d.P x) = d.Q x * d.W x := by
  rw [d.P_factor]
  by_cases hx : d.raw x = 0
  · have hk : 2 * n - 1 ≠ 0 := by have := d.hn; omega
    simp [Q, hx, zero_pow hk]
  · rw [(d.raw_pos_data hx).2.2]
    have hn : (0 : ℝ) < n := by exact_mod_cast d.hn
    field_simp
    ring

private lemma contRaw : Continuous d.raw := by
  apply continuous_of_tsupport
  intro x hx
  have hu : x ∈ d.U := by
    apply d.supp_pow_U (k := 1) one_ne_zero
    simpa only [pow_one] using hx
  have hW := (d.derivW x hu).continuousAt
  have h : ContinuousAt (fun z => max (1 - d.W z / (n : ℝ)) 0) x :=
    (continuousAt_const.sub (hW.div_const _)).max continuousAt_const
  apply h.congr
  filter_upwards [d.op.mem_nhds hu] with z hz
  exact (d.raw_eq hz).symm

lemma contP : Continuous d.P := d.contRaw.pow _
lemma contQ : Continuous d.Q := d.contRaw.pow _

private lemma pos_pow_deriv (k : ℕ) (hk : 2 ≤ k) (t : ℝ) :
    HasDerivAt (fun s : ℝ => max s 0 ^ k) ((k : ℝ) * max t 0 ^ (k - 1)) t := by
  have hp : k ≠ 0 := by omega
  have hq : k - 1 ≠ 0 := by omega
  rcases lt_trichotomy t 0 with ht | ht | ht
  · rw [max_eq_right ht.le, zero_pow hq, mul_zero]
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with z hz
    exact (congrArg (fun a : ℝ => a ^ k) (max_eq_right (le_of_lt hz))).trans (zero_pow hp)
  · subst t
    rw [max_self, zero_pow hq, mul_zero, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
    apply HasDerivWithinAt.union
    · apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_mem _ Set.self_mem_Iic
      intro z hz
      exact (congrArg (fun a : ℝ => a ^ k) (max_eq_right (show z ≤ 0 from hz))).trans (zero_pow hp)
    · have h : HasDerivAt (fun z : ℝ => z ^ k) 0 0 := by
        simpa only [zero_pow hq, mul_zero] using hasDerivAt_pow k (0 : ℝ)
      apply h.hasDerivWithinAt.congr_of_mem _ Set.self_mem_Ici
      intro z hz
      exact congrArg (fun a : ℝ => a ^ k) (max_eq_left (show 0 ≤ z from hz))
  · rw [max_eq_left ht.le]
    apply (hasDerivAt_pow k t).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with z hz
    exact congrArg (fun a : ℝ => a ^ k) (max_eq_left (le_of_lt hz))

private lemma profile_deriv {k : ℕ} (hk : 0 < k) (t : ℝ) :
    HasDerivAt (fun s : ℝ => max (1 - s / (k : ℝ)) 0 ^ (2 * k))
      (-2 * max (1 - t / (k : ℝ)) 0 ^ (2 * k - 1)) t := by
  have hn : (0 : ℝ) < k := by exact_mod_cast hk
  have h : HasDerivAt (fun z : ℝ => 1 - z / (k : ℝ)) (-(1 / (k : ℝ))) t :=
    ((hasDerivAt_id' t).div_const _).const_sub _
  apply ((pos_pow_deriv (2 * k) (by omega) _).comp t h).congr_deriv
  push_cast
  field_simp

private lemma derivP (x : X) : HasFDerivAt d.P ((-2 * d.Q x) • d.φ x) x := by
  by_cases hx : x ∈ d.U
  · rw [Q, d.raw_eq hx]
    apply ((profile_deriv d.hn (d.W x)).comp_hasFDerivAt x (d.derivW x hx)).congr_of_eventuallyEq
    filter_upwards [d.op.mem_nhds hx] with z hz
    simp only [P, d.raw_eq hz, Function.comp_apply]
  · have hq : d.Q x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (d.supportQ h))
    rw [hq, mul_zero, zero_smul]
    exact HasFDerivAt.of_notMem_tsupport ℝ (fun h => hx (d.supportP h))

lemma dP (x v : X) : fderiv ℝ d.P x v = -2 * d.Q x * d.φ x v := by
  rw [(d.derivP x).fderiv]
  rfl

lemma diffP : ContDiff ℝ 1 d.P := by
  refine contDiff_one_iff_fderiv.mpr ⟨fun x => (d.derivP x).differentiableAt, ?_⟩
  apply continuous_of_tsupport
  intro x hx
  have hu := d.supportP (tsupport_fderiv_subset ℝ hx)
  have he : fderiv ℝ d.P = fun z => (-2 * d.Q z) • d.φ z := funext fun z => (d.derivP z).fderiv
  rw [he]
  exact (continuousAt_const.mul d.contQ.continuousAt).smul (d.derivφ x hu).continuousAt


section Integrals
variable [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]

lemma P_int : Integrable d.P μ :=
  d.contP.integrable_of_hasCompactSupport d.compactP

lemma Q_int : Integrable d.Q μ :=
  d.contQ.integrable_of_hasCompactSupport d.compactQ

private lemma product_int {g h : X → ℝ}
    (hg : Continuous g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ d.U)
    (hh : ∀ x ∈ d.U, ContinuousAt h x) :
    Integrable (fun x => g x * h x) μ := by
  have ht : Continuous (g * h) := by
    apply continuous_of_tsupport
    intro x hx
    exact hg.continuousAt.mul (hh x (hs (tsupport_mul_subset_left hx)))
  exact ht.integrable_of_hasCompactSupport hc.mul_right

lemma P_L_int (v : X) : Integrable (fun x => d.P x * d.L x v v) μ :=
  d.product_int μ d.contP d.compactP d.supportP
    (fun x hx => ((d.contL x hx).clm_apply continuousAt_const).clm_apply continuousAt_const)

lemma Q_sq_int (v : X) : Integrable (fun x => d.Q x * (d.φ x v) ^ 2) μ :=
  d.product_int μ d.contQ d.compactQ d.supportQ
    (fun x hx => ((d.derivφ x hx).continuousAt.clm_apply continuousAt_const).pow 2)

/-- Integration by parts only calls for differentiability of the inverse
map at points of the topological support of P. -/
lemma ibp [FiniteDimensional ℝ X] (v : X) :
    2 * (∫ x, d.Q x * (d.φ x v) ^ 2 ∂μ) = ∫ x, d.P x * d.L x v v ∂μ := by
  have h1 : Integrable (fun x => (-2 * d.Q x * d.φ x v) * d.φ x v) μ := by
    convert (d.Q_sq_int μ v).const_mul (-2) using 1
    funext x
    ring
  have h2 : Integrable (fun x => d.P x * d.φ x v) μ :=
    d.product_int μ d.contP d.compactP d.supportP
      (fun x hx => (d.derivφ x hx).continuousAt.clm_apply continuousAt_const)
  have hp (x : X) (_ : x ∈ tsupport (fun z => d.φ z v)) :
      HasLineDerivAt ℝ d.P (-2 * d.Q x * d.φ x v) x v :=
    (d.derivP x).hasLineDerivAt v
  have hφ (x : X) (hx : x ∈ tsupport d.P) :
      HasLineDerivAt ℝ (fun z => d.φ z v) (d.L x v v) x v :=
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x
      (d.derivφ x (d.supportP hx))).hasLineDerivAt v
  have h : (∫ x, d.P x * d.L x v v ∂μ) =
      -∫ x, (-2 * d.Q x * d.φ x v) * d.φ x v ∂μ :=
    integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := μ) (B := ContinuousLinearMap.mul ℝ ℝ)
      (f := d.P) (g := fun x => d.φ x v)
      (f' := fun x => -2 * d.Q x * d.φ x v) (g' := fun x => d.L x v v)
      (v := v) h1 (d.P_L_int μ v) h2 hp hφ
  rw [h, ← integral_neg, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by ring

end Integrals
end CutoffData
end DualExt

