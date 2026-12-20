import Dual.GeoDefs

noncomputable section
open Set Filter
open scoped Topology
namespace DualExt

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {m : ℕ} {a : Fin m → X} {c : Fin m → ℝ}

lemma T_zero (a : Fin m → X) (c : Fin m → ℝ) : T a c 0 = 0 := by
  simp [T]

lemma zero_mem_range_T (a : Fin m → X) (c : Fin m → ℝ) :
    (0 : X) ∈ Set.range (T a c) := ⟨0, T_zero a c⟩

lemma contDiff_T (a : Fin m → X) (c : Fin m → ℝ) : ContDiff ℝ 1 (T a c) := by
  unfold T
  apply ContDiff.sum
  intro i _
  exact (((ContinuousLinearMap.apply ℝ ℝ (a i)).contDiff.div_const (c i)).arctan).smul
    contDiff_const

lemma hasFDerivAt_T (a : Fin m → X) (c : Fin m → ℝ) (φ : StrongDual ℝ X) :
    HasFDerivAt (T a c) (M a c φ) φ := by
  unfold T M B
  apply HasFDerivAt.fun_sum
  intro i _
  have h1 : HasDerivAt (fun z : ℝ => Real.arctan (z / c i)) (weight a c φ i)
      (φ (a i)) := by
    apply (((hasDerivAt_id' (φ (a i))).div_const (c i)).arctan).congr_deriv
    unfold weight
    ring
  have h2 := h1.comp_hasFDerivAt (f := fun ψ : StrongDual ℝ X => ψ (a i))
    (f' := ContinuousLinearMap.apply ℝ ℝ (a i)) φ
    (ContinuousLinearMap.apply ℝ ℝ (a i)).hasFDerivAt
  exact h2.smul_const (a i)

private lemma atan_pair {u v r : ℝ} (hr : 0 < r) :
    0 ≤ (Real.arctan (u / r) - Real.arctan (v / r)) * (u - v) := by
  rcases le_total u v with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (Real.arctan_mono (div_le_div_of_nonneg_right h hr.le)))
      (sub_nonpos.mpr h)
  · exact mul_nonneg
      (sub_nonneg.mpr (Real.arctan_mono (div_le_div_of_nonneg_right h hr.le)))
      (sub_nonneg.mpr h)

/-- Pair the increment with the difference of the two dual points. -/
lemma T_injective (ha : Total a) (hc : ∀ i, 0 < c i) : Function.Injective (T a c) := by
  intro φ ψ h
  have hz : ∑ i, (Real.arctan (φ (a i) / c i) - Real.arctan (ψ (a i) / c i)) *
      (φ (a i) - ψ (a i)) = 0 := by
    have he : (φ - ψ) (T a c φ - T a c ψ) = 0 := by rw [h, sub_self, map_zero]
    simpa only [T, ← Finset.sum_sub_distrib, ← sub_smul, map_sum, map_smul,
      _root_.sub_apply, smul_eq_mul] using he
  apply sub_eq_zero.mp
  apply ha
  intro i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    atan_pair (u := φ (a j)) (v := ψ (a j)) (hc j))).mp hz i (Finset.mem_univ _)
  change φ (a i) - ψ (a i) = 0
  rcases mul_eq_zero.mp hi with he | he
  · exact sub_eq_zero.mpr ((div_left_inj' (hc i).ne').mp
      (Real.arctan_injective (sub_eq_zero.mp he)))
  · exact he

lemma invT_T (ha : Total a) (hc : ∀ i, 0 < c i) (φ : StrongDual ℝ X) :
    invT a c (T a c φ) = φ := Function.leftInverse_invFun (T_injective ha hc) φ

lemma T_invT {x : X} (hx : x ∈ Set.range (T a c)) : T a c (invT a c x) = x :=
  Function.invFun_eq hx

lemma W_zero (ha : Total a) (hc : ∀ i, 0 < c i) : W a c 0 = 0 := by
  have h : invT a c 0 = 0 := by simpa only [T_zero] using invT_T ha hc 0
  simp [W, h]

lemma W_nonneg (a : Fin m → X) (hc : ∀ i, 0 < c i) (x : X) : 0 ≤ W a c x := by
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (div_nonneg (hc i).le (by norm_num))
    (Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _)))

lemma two_mul_W_le_energy (hc : ∀ i, 0 < c i) (x : X) :
    2 * W a c x ≤ energy a c (invT a c x) := by
  unfold W energy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let u := invT a c x (a i)
  have hi := hc i
  have hl : Real.log (1 + (u / c i)^2) ≤ (u / c i)^2 := by
    simpa using Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (u / c i)^2)
  calc
    _ = c i * Real.log (1 + (u / c i)^2) := by dsimp [u]; ring
    _ ≤ c i * (u / c i)^2 := mul_le_mul_of_nonneg_left hl hi.le
    _ = u^2 / c i := by field_simp

variable [FiniteDimensional ℝ X]

lemma isOpen_range_T (ha : Total a) (hc : ∀ i, 0 < c i) :
    IsOpen (Set.range (T a c)) := by
  choose e he using (fun φ => M_invertible ha hc φ)
  apply IsOpenMap.isOpen_range
  apply isOpenMap_of_hasStrictFDerivAt_equiv (f' := e)
  intro φ
  rw [he φ]
  exact (contDiff_T a c).contDiffAt.hasStrictFDerivAt' (hasFDerivAt_T a c φ) (by simp)

lemma hasFDerivAt_invT (ha : Total a) (hc : ∀ i, 0 < c i) {x : X}
    (hx : x ∈ Set.range (T a c)) :
    HasFDerivAt (invT a c) (M a c (invT a c x)).inverse x := by
  obtain ⟨φ, rfl⟩ := hx
  obtain ⟨e, he⟩ := M_invertible ha hc φ
  have hd : HasFDerivAt (T a c) (e : StrongDual ℝ X →L[ℝ] X) φ := by
    rw [he]
    exact hasFDerivAt_T a c φ
  have hs := (contDiff_T a c).contDiffAt.hasStrictFDerivAt' hd (by simp)
  rw [invT_T ha hc, ← he, ContinuousLinearMap.inverse_equiv]
  exact (hs.to_local_left_inverse (g := invT a c)
    (Eventually.of_forall (invT_T ha hc))).hasFDerivAt

lemma contDiffAt_invT (ha : Total a) (hc : ∀ i, 0 < c i) {x : X}
    (hx : x ∈ Set.range (T a c)) : ContDiffAt ℝ 1 (invT a c) x := by
  obtain ⟨φ, rfl⟩ := hx
  obtain ⟨e, he⟩ := M_invertible ha hc φ
  have hd : HasFDerivAt (T a c) (e : StrongDual ℝ X →L[ℝ] X) φ := by
    rw [he]
    exact hasFDerivAt_T a c φ
  have hC : ContDiffAt ℝ 1 (T a c) φ := (contDiff_T a c).contDiffAt
  apply (hC.to_localInverse hd (by simp)).congr_of_eventuallyEq
  exact (hC.hasStrictFDerivAt' hd (by simp)).localInverse_unique
    (g := invT a c) (Eventually.of_forall (invT_T ha hc))

private lemma hasDerivAt_log_weight (z : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ => r / 2 * Real.log (1 + (t/r)^2))
      (((1 / r) / (1 + (z / r)^2)) * z) z := by
  have hp : 0 < 1 + (z / r)^2 := by positivity
  have hd := (((hasDerivAt_id' z).div_const r).pow 2).const_add (1:ℝ)
  apply ((hd.log hp.ne').const_mul (r/2)).congr_deriv
  norm_num
  field_simp

omit [FiniteDimensional ℝ X] in
/-- In dual coordinates the derivative of the potential factors through DT. -/
private lemma potential_derivative (a : Fin m → X) (hc : ∀ i, 0 < c i)
    (φ : StrongDual ℝ X) :
    HasFDerivAt (fun ψ : StrongDual ℝ X =>
      ∑ i, c i / 2 * Real.log (1 + (ψ (a i) / c i)^2))
      (φ.comp (M a c φ)) φ := by
  let L : Fin m → StrongDual ℝ (StrongDual ℝ X) := fun i =>
    (weight a c φ i * φ (a i)) • ContinuousLinearMap.apply ℝ ℝ (a i)
  have hL : ∑ i, L i = φ.comp (M a c φ) := by
    ext ψ
    simp only [L, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply, M, B_pair]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [← hL]
  apply HasFDerivAt.fun_sum
  intro i _
  have h1 := (hasDerivAt_log_weight (φ (a i)) (hc i)).comp_hasFDerivAt
    (f := fun ψ : StrongDual ℝ X => ψ (a i))
    (f' := ContinuousLinearMap.apply ℝ ℝ (a i)) φ
    (ContinuousLinearMap.apply ℝ ℝ (a i)).hasFDerivAt
  exact h1

lemma hasFDerivAt_W (ha : Total a) (hc : ∀ i, 0 < c i) {x : X}
    (hx : x ∈ Set.range (T a c)) : HasFDerivAt (W a c) (invT a c x) x := by
  have h := (potential_derivative a hc (invT a c x)).comp x (hasFDerivAt_invT ha hc hx)
  refine h.congr_fderiv ?_
  ext y
  simp only [ContinuousLinearMap.comp_apply, (M_invertible ha hc (invT a c x)).self_apply_inverse]

lemma continuousAt_invM (ha : Total a) (hc : ∀ i, 0 < c i) {x : X}
    (hx : x ∈ Set.range (T a c)) :
    ContinuousAt (fun y => (M a c (invT a c y)).inverse) x := by
  apply ((contDiffAt_invT ha hc hx).continuousAt_fderiv (by simp)).congr
  filter_upwards [(isOpen_range_T ha hc).mem_nhds hx] with y hy
  exact (hasFDerivAt_invT ha hc hy).fderiv

end DualExt
