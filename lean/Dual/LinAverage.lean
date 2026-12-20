import Dual.LinDefs

noncomputable section
open scoped Pointwise

namespace DualExt

/-- The shifts work for every base point in a prescribed compact set.
This allows the grid for a new direction to be chosen after the old one. -/
private theorem linAverageOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hseg : SegmentInput E) {s : ℝ} (hs : 0 < s)
    {G : E → LOne} (hG : ContDiff ℝ 1 G) (S : Finset E)
    (hunit : ∀ v ∈ S, ‖v‖ = 1)
    (hsep : ∀ v ∈ S, ∀ x, 19 / 20 * s ≤ dist (G (x + v)) (G x)) :
    ∀ K : Set E, IsCompact K → ∃ n : ℕ, 0 < n ∧ ∃ y : Fin n → E,
      ∀ x ∈ K, ∀ v ∈ S,
        9 / 10 * s * (n : ℝ) ≤ ∑ i, ‖fderiv ℝ G (x + y i) v‖ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro K hK
    exact ⟨1, Nat.one_pos, fun _ => 0, fun _ _ v hv => (Finset.notMem_empty v hv).elim⟩
  | insert v S _ ih =>
    rw [Finset.forall_mem_insert] at hunit hsep
    intro K hK
    let B : Set E := (fun t : ℝ => t • v) '' Set.Icc (0 : ℝ) 1
    have hB : IsCompact B := isCompact_Icc.image (continuous_id.smul continuous_const)
    obtain ⟨n, hn, y, hy⟩ := ih hunit.2 hsep.2 (K + B) (hK.add hB)
    obtain ⟨m, hm, t, ht, htavg⟩ := hseg s hs G hG v hunit.1 hsep.1
      (K + Set.range y) (hK.add (Set.finite_range y).isCompact)
    let z : Fin n × Fin m → E := fun ij => y ij.1 + t ij.2 • v
    let e : Fin n × Fin m ≃ Fin (n * m) := finProdFinEquiv
    refine ⟨n * m, Nat.mul_pos hn hm, fun i => z (e.symm i), ?_⟩
    intro x hx w hw
    let a : Fin n × Fin m → ℝ := fun ij => ‖fderiv ℝ G (x + z ij) w‖
    change _ ≤ ∑ i, a (e.symm i)
    rw [e.symm.sum_comp a]
    rcases Finset.mem_insert.mp hw with h | hw'
    · subst w
      rw [Fintype.sum_prod_type]
      calc
        _ = ∑ _i : Fin n, 9 / 10 * s * (m : ℝ) := by
          simp only [Nat.cast_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro i _
          have hxi : x + y i ∈ K + Set.range y := Set.add_mem_add hx ⟨i, rfl⟩
          simpa only [a, z, add_assoc] using htavg (x + y i) hxi
    · rw [Fintype.sum_prod_type_right]
      calc
        _ = ∑ _j : Fin m, 9 / 10 * s * (n : ℝ) := by
          simp only [Nat.cast_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          ring
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro j _
          have hxj : x + t j • v ∈ K + B := Set.add_mem_add hx ⟨t j, ht j, rfl⟩
          refine (hy (x + t j • v) hxj w hw').trans_eq ?_
          apply Finset.sum_congr rfl
          intro i _
          have hshift : x + t j • v + y i = x + z (i, j) := by
            change x + t j • v + y i = x + (y i + t j • v)
            rw [add_assoc, add_comm (t j • v) (y i)]
          exact congrArg (fun b => ‖fderiv ℝ G b w‖) hshift

/-- A single finite family of points suffices for every direction in the given set. -/
theorem linAverage (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hs : SegmentInput E) : AverageInput E := by
  intro s hpos G hG S hunit hsep
  obtain ⟨n, hn, y, hy⟩ :=
    linAverageOn hs hpos hG S hunit hsep {(0 : E)} isCompact_singleton
  refine ⟨n, hn, y, ?_⟩
  simpa only [zero_add] using hy 0 (Set.mem_singleton _)

end DualExt

