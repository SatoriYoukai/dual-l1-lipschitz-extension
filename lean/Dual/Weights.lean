import Dual.BForm

/-!
# Finite reweighting of the generators

For A = ∑ᵢ aᵢ ⊗ aᵢ / cᵢ put λᵢ = (A⁻¹ aᵢ)(aᵢ)/cᵢ. The update
cᵢ ↦ (cᵢ + λᵢ)/2 preserves λᵢ ≤ cᵢ, including at zero generators.
Since the λᵢ sum to the dimension, the excess mass halves at every update.
-/
noncomputable section
namespace DualExt

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {m : ℕ} {a : Fin m → X} {d e c : Fin m → ℝ}

lemma B_inverse_trace (ha : Total a) (hd : ∀ i, 0 < d i) :
    ∑ i, d i * (B a d).inverse (a i) (a i) = (Module.finrank ℝ X : ℝ) := by
  let F : Fin m → X →ₗ[ℝ] ℝ := fun i ↦ {
    toFun := fun x ↦ d i * (B a d).inverse x (a i)
    map_add' := by intros; simp [map_add, mul_add]
    map_smul' := by intros; simp [map_smul, mul_left_comm] }
  have h : (∑ i, (F i).smulRight (a i)) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smulRight_apply, LinearMap.id_apply]
    change (∑ i, (d i * (B a d).inverse x (a i)) • a i) = x
    rw [← B_apply, (B_invertible ha hd).self_apply_inverse]
  have ht := congrArg (LinearMap.trace ℝ X) h
  simp only [map_sum, LinearMap.trace_smulRight, LinearMap.trace_id] at ht
  exact ht

lemma B_inverse_antitone (ha : Total a) (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i)
    (hle : ∀ i, d i ≤ e i) (x : X) :
    (B a e).inverse x x ≤ (B a d).inverse x x := by
  let φ := (B a d).inverse x
  let r : Fin m → ℝ := fun i ↦ d i * φ (a i)
  have hr : (∑ i, r i • a i) = x := by
    dsimp only [r, φ]
    rw [← B_apply, (B_invertible ha hd).self_apply_inverse]
  have h := B_bound ha he r
  rw [hr] at h
  refine h.trans ?_
  rw [B_inv_quad ha hd x]
  apply Finset.sum_le_sum
  intro i _
  rw [div_le_iff₀ (he i)]
  dsimp only [r, φ]
  linarith only [mul_le_mul_of_nonneg_left (hle i)
    (mul_nonneg (hd i).le (sq_nonneg ((B a d).inverse x (a i))))]

private def Balanced (a : Fin m → X) (c : Fin m → ℝ) : Prop :=
  (∀ i, 0 < c i) ∧
  ∀ i, (B a (fun j ↦ 1 / c j)).inverse (a i) (a i) ≤ (c i)^2

private lemma balanced_initial (ha : Total a) :
    Balanced a (fun _ ↦ 1) := by
  classical
  refine ⟨fun _ ↦ zero_lt_one, ?_⟩
  intro i
  have h := B_bound ha (d := fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    (fun j ↦ if i = j then 1 else 0)
  simpa [ite_smul, apply_ite] using h

private lemma balanced_update (ha : Total a) (hc : Balanced a c) :
    ∃ b : Fin m → ℝ, Balanced a b ∧
      (∑ i, b i) = ((∑ i, c i) + (Module.finrank ℝ X : ℝ)) / 2 := by
  let d : Fin m → ℝ := fun i ↦ 1 / c i
  let r : Fin m → ℝ := fun i ↦ (B a d).inverse (a i) (a i)
  let l : Fin m → ℝ := fun i ↦ d i * r i
  let b : Fin m → ℝ := fun i ↦ (c i + l i) / 2
  have hd (i : Fin m) : 0 < d i := one_div_pos.mpr (hc.1 i)
  have hr (i : Fin m) : 0 ≤ r i := by
    dsimp only [r]
    rw [B_inv_quad ha hd]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hd j).le (sq_nonneg _)
  have hl (i : Fin m) : l i ≤ c i := by
    change 1 / c i * r i ≤ c i
    rw [one_div, inv_mul_le_iff₀ (hc.1 i), ← pow_two]
    exact hc.2 i
  have hb (i : Fin m) : 0 < b i :=
    div_pos (add_pos_of_pos_of_nonneg (hc.1 i) (mul_nonneg (hd i).le (hr i))) (by norm_num)
  have hle (i : Fin m) : d i ≤ 1 / b i := by
    apply one_div_le_one_div_of_le (hb i)
    dsimp only [b]
    linarith only [hl i]
  refine ⟨b, ⟨hb, ?_⟩, ?_⟩
  · intro i
    refine (B_inverse_antitone ha hd (fun j ↦ one_div_pos.mpr (hb j)) hle (a i)).trans ?_
    have he : c i * l i = r i := by
      change c i * (1 / c i * r i) = r i
      rw [one_div, mul_inv_cancel_left₀ (hc.1 i).ne']
    change r i ≤ ((c i + l i) / 2)^2
    linarith only [he, sq_nonneg (c i - l i)]
  · have hsum : (∑ i, l i) = (Module.finrank ℝ X : ℝ) := B_inverse_trace ha hd
    dsimp only [b]
    rw [← Finset.sum_div, Finset.sum_add_distrib, hsum]

theorem exists_weights (ha : Total a) (hn : 0 < Module.finrank ℝ X) :
    ∃ c : Fin m → ℝ, (∀ i, 0 < c i) ∧
      (∑ i, c i) ≤ 2 * (Module.finrank ℝ X : ℝ) ∧
      ∀ i, (B a (fun j ↦ 1 / c j)).inverse (a i) (a i) ≤ (c i)^2 := by
  have hn' : (1 : ℝ) ≤ Module.finrank ℝ X := by exact_mod_cast hn
  have h (k : ℕ) : ∃ c : Fin m → ℝ, Balanced a c ∧
      ((∑ i, c i) ≤ 2 * (Module.finrank ℝ X : ℝ) ∨
       (∑ i, c i) ≤ (m : ℝ) - (k : ℝ) / 2) := by
    induction k with
    | zero =>
      refine ⟨_, balanced_initial ha, Or.inr ?_⟩
      simp
    | succ k ih =>
      obtain ⟨c, hc, hsum⟩ := ih
      by_cases hsmall : (∑ i, c i) ≤ 2 * (Module.finrank ℝ X : ℝ)
      · exact ⟨c, hc, Or.inl hsmall⟩
      obtain ⟨b, hb, hmass⟩ := balanced_update ha hc
      refine ⟨b, hb, Or.inr ?_⟩
      rw [Nat.cast_succ]
      linarith only [hn', hmass, hsum.resolve_left hsmall, not_le.mp hsmall]
  obtain ⟨c, hc, hsum⟩ := h (2 * m)
  refine ⟨c, hc.1, ?_, hc.2⟩
  rcases hsum with hsmall | hlarge
  · exact hsmall
  · push_cast at hlarge
    linarith only [hn', hlarge]

end DualExt

