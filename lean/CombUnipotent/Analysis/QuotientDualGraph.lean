import CombUnipotent.Analysis.QuotientDualClosed

/-! # Automatic continuity of a linear identification by its closed graph -/

noncomputable section
namespace BMSZ.Analysis.QuotientDual
open Filter Topology UniformSpace
open scoped Pointwise

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [BaireSpace E] [FirstCountableTopology E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F]
  [IsUniformAddGroup F] [ContinuousSMul ℂ F] (T : E →ₗ[ℂ] F)

theorem approximate {x : E} {V : ℕ → Set F} (hv : ∀ n, V n ∈ 𝓝 0)
    (hx : x ∈ closure (T ⁻¹' V 0)) :
    ∃ z : ℕ → E, z 0 = 0 ∧ Tendsto z atTop (𝓝 x) ∧
      ∀ n, T (z (n+1)) - T (z n) ∈ V n := by
  obtain ⟨U,hU⟩ := (𝓝 x).exists_antitone_basis
  let S (n : ℕ) := {y : E | x - y ∈ closure (T ⁻¹' V n)}
  have step (n : ℕ) (z : S n) : ∃ w : S (n+1), w.val ∈ U n ∧
      T w.val - T z.val ∈ V n := by
    have h₁ : Tendsto (fun y ↦ z.val + y) (𝓝 (x-z.val)) (𝓝 x) :=
      (continuous_const.add continuous_id).tendsto' _ _ (add_sub_cancel _ _)
    have h₂ : Tendsto (fun y ↦ x - (z.val + y)) (𝓝 (x-z.val)) (𝓝 0) :=
      (continuous_const.sub (continuous_const.add continuous_id)).tendsto' _ _ (by simp)
    obtain ⟨y,⟨hy,hz⟩,ht⟩ := mem_closure_iff_nhds.mp z.property _
      (inter_mem (h₁ (hU.mem n)) (h₂ (closure_nhds T (hv (n+1)))))
    refine ⟨⟨z.val + y,hz⟩,hy,?_⟩
    change T (z.val + y) - T z.val ∈ V n
    rw [map_add,add_sub_cancel_left]
    exact ht
  choose next hn ht using step
  let z : ∀ n, S n := Nat.rec (motive := fun n ↦ S n)
    ⟨0,by simpa [S] using hx⟩ next
  refine ⟨fun n ↦ (z n).val,rfl,?_,fun n ↦ ht n (z n)⟩
  rw [← tendsto_add_atTop_iff_nat 1]
  exact hU.tendsto fun n ↦ hn n (z n)

variable [FirstCountableTopology F] [CompleteSpace F]

theorem continuous_of_graph
    (closed : ∀ (x : E) (y : F) (z : ℕ → E),
      Tendsto z atTop (𝓝 x) → Tendsto (fun n ↦ T (z n)) atTop (𝓝 y) → T x = y) :
    Continuous T := by
  apply continuous_of_continuousAt_zero T
  rw [ContinuousAt,map_zero]
  intro W hw
  change T ⁻¹' W ∈ 𝓝 0
  obtain ⟨U,hu,hc,hs⟩ := exists_mem_nhds_isClosed_subset hw
  obtain ⟨V,hv,ha⟩ := IsTopologicalAddGroup.exists_antitone_basis_nhds_zero F
  obtain ⟨i,hi⟩ := hv.mem_iff.mp hu
  refine mem_of_superset (closure_nhds T (hv.mem (i + 0 + 1))) ?_
  intro x hx
  obtain ⟨z,hz,hl,hd⟩ := approximate T (V := fun n ↦ V (i+n+1)) (fun _ ↦ hv.mem _) hx
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete
    (telescope_cauchy (z := fun n ↦ T (z n)) hv ha hd)
  change T x ∈ W
  rw [closed x y z hl hy]
  apply hs
  apply hc.mem_of_tendsto hy
  exact Eventually.of_forall fun n ↦ hi (by
    simpa only [hz,map_zero,sub_zero,add_zero] using
      telescope (z := fun m ↦ T (z m)) hv ha hd (Nat.zero_le n))

end BMSZ.Analysis.QuotientDual
