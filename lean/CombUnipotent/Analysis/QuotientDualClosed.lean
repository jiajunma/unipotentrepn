import CombUnipotent.Analysis.OpenCellSmoothing
import CombUnipotent.Analysis.StandardControl

/-!
# Closed graphs for complex Fréchet spaces

A Baire argument first controls closures of preimages. Successive
approximations with summable neighborhoods remove those closures.
The proof works for topological vector spaces without a choice of norm.
-/

noncomputable section
namespace BMSZ.Analysis.QuotientDual
open Filter Topology UniformSpace
open scoped Pointwise

section
variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [BaireSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℂ F]

theorem closure_nhds (T : E →ₗ[ℂ] F) {V : Set F} (hv : V ∈ 𝓝 (0 : F)) :
    closure (T ⁻¹' V) ∈ 𝓝 (0 : E) := by
  have h : (fun x : F × F ↦ x.1 - x.2) ⁻¹' V ∈ 𝓝 ((0,0) : F × F) :=
    (continuous_sub.tendsto' _ _ (sub_zero 0)) hv
  obtain ⟨U,hu,W,hw,huw⟩ := mem_nhds_prod_iff.mp h
  let c := fun n : ℕ ↦ (n : ℂ) + 1
  let S := fun n ↦ {x : E | (c n)⁻¹ • T x ∈ U ∩ W}
  have hcov : ⋃ n, closure (S n) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hl : Tendsto (fun n : ℕ ↦ (c n)⁻¹ • T x) atTop (𝓝 0) := by
      simpa only [c,one_div,zero_smul] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).smul_const (T x)
    obtain ⟨n,hn⟩ := (hl.eventually (inter_mem hu hw)).exists
    exact Set.mem_iUnion.mpr ⟨n,subset_closure hn⟩
  obtain ⟨n,x,hx⟩ := nonempty_interior_of_iUnion_of_closed (fun _ ↦ isClosed_closure) hcov
  have hc : c n ≠ 0 := by
    unfold c
    exact_mod_cast Nat.succ_ne_zero n
  have hm : Set.MapsTo (fun z : E × E ↦ (c n)⁻¹ • (z.1 - z.2))
      (S n ×ˢ S n) (T ⁻¹' V) := by
    rintro ⟨y,z⟩ ⟨hy,hz⟩
    change T ((c n)⁻¹ • (y - z)) ∈ V
    rw [map_smul,map_sub,smul_sub]
    exact huw (a := ((c n)⁻¹ • T y,(c n)⁻¹ • T z)) ⟨hy.1,hz.2⟩
  have hm' := hm.closure (by fun_prop)
  rw [closure_prod_eq] at hm'
  have hh : Tendsto (fun z : E ↦ c n • z + x) (𝓝 0) (𝓝 x) :=
    (show Continuous fun z : E ↦ c n • z + x by fun_prop).tendsto' _ _ (by simp)
  filter_upwards [hh (mem_interior_iff_mem_nhds.mp hx)] with y hy
  simpa only [add_sub_cancel_right,inv_smul_smul₀ hc] using
    hm' (x := (c n • y + x,x)) ⟨hy,interior_subset hx⟩

end

section
variable {F : Type*} [AddCommGroup F] [UniformSpace F] [IsUniformAddGroup F]
  {V : ℕ → Set F} (hv : (𝓝 (0 : F)).HasAntitoneBasis V)
  (ha : ∀ n, V (n+1) + V (n+1) ⊆ V n)
  {z : ℕ → F} {i : ℕ} (hz : ∀ k, z (k+1) - z k ∈ V (i + k + 1))

include hv ha hz in
omit [IsUniformAddGroup F] in
theorem telescope {m n : ℕ} (h : m ≤ n) :
    z n - z m ∈ V (i + m) := by
  refine Nat.decreasingInduction' ?_ h ?_
  · intro k _ _ ih
    exact ha _ ⟨_,ih,_,hz k,sub_add_sub_cancel _ _ _⟩
  · rw [sub_self]
    exact mem_of_mem_nhds (hv.mem _)

include hv ha hz in
theorem telescope_cauchy : CauchySeq z := by
  have hb : (uniformity F).HasBasis (fun _ ↦ True) fun j ↦ {p | p.1 - p.2 ∈ V j} := by
    simpa only [uniformity_eq_comap_nhds_zero_swapped,sub_eq_add_neg] using!
      (hv.toHasBasis.comap fun p : F × F ↦ p.1 - p.2)
  rw [hb.cauchySeq_iff']
  exact fun m _ ↦ ⟨m,fun n h ↦ hv.antitone (Nat.le_add_left _ _) (telescope hv ha hz h)⟩

end

end BMSZ.Analysis.QuotientDual
