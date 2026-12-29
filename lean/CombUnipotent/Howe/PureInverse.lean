import CombUnipotent.Howe.BilinearGraph
import CombUnipotent.Howe.TensorSlice
import CombUnipotent.Analysis.QuotientDualRecognition

/-!
# Surjectivity from lifting elementary tensors

Divide the domain by the kernel. The lift of a pure tensor to this
Fréchet quotient is unique and separately continuous by closed graphs.
Its continuous bilinear extension gives a right inverse on the
completed projective tensor. This proves openness as well.
-/

noncomputable section
namespace BMSZ.Howe.Tensor
open Analysis Analysis.QuotientDual

attribute [local instance] uniform_scalar

variable {E F W : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [IsUniformAddGroup E] [PolynormableSpace ℂ E] [FirstCountableTopology E]
  [CompleteSpace E] [T2Space E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [PolynormableSpace ℂ F] [FirstCountableTopology F] [CompleteSpace F] [T2Space F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [PolynormableSpace ℂ W] [FirstCountableTopology W] [CompleteSpace W]
  (q : W →L[ℂ] CompletedTensor E F) (h : ∀ x y, ∃ w, q w = pureTensor x y)

include h

theorem pure_inverse [T2Space W] (hi : Function.Injective q) :
    ∃ t : CompletedTensor E F →L[ℂ] W, Function.RightInverse t q := by
  choose v hv using h
  have he (x y) : q (v x y) = CompletedTensor.pure x y := hv x y
  let b : E →ₗ[ℂ] F →ₗ[ℂ] W := {
    toFun := fun x ↦ {
      toFun := v x
      map_add' := fun y z ↦ hi (by rw [he,map_add q,he,he,map_add])
      map_smul' := fun c y ↦ hi (by rw [he,map_smul q,he,map_smul,RingHom.id_apply]) }
    map_add' := fun x z ↦ LinearMap.ext fun y ↦ hi (by
      change q (v (x + z) y) = q (v x y + v z y)
      rw [he,map_add q,he,he,map_add,LinearMap.add_apply])
    map_smul' := fun c x ↦ LinearMap.ext fun y ↦ hi (by
      change q (v (c • x) y) = q (c • v x y)
      rw [he,map_smul q,he,map_smul,LinearMap.smul_apply]) }
  have ht : Continuous (fun z : E × F ↦ q (b z.1 z.2)) :=
    continuous_pureTensor.congr fun z ↦ (hv z.1 z.2).symm
  obtain ⟨t,ht⟩ := OpenCell.Induction.extend b (bilinear_lift q hi b ht)
  have eq : q.comp t = ContinuousLinearMap.id ℂ _ := by
    apply CompletedTensor.ext
    intro x y
    rw [ContinuousLinearMap.comp_apply,ht]
    exact hv x y
  exact ⟨t,fun z ↦ DFunLike.congr_fun eq z⟩

theorem pure_open : Function.Surjective q ∧ IsOpenMap q := by
  have hc : IsClosed (q.ker : Set W) := q.isClosed_ker
  have := first_quotient q.ker
  have := polynormable_quotient q.ker
  let : UniformSpace (W ⧸ q.ker) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (W ⧸ q.ker) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (W ⧸ q.ker) := QuotientAddGroup.completeSpace_right _ q.ker.toAddSubgroup
  let r := q.ker.liftQL q le_rfl
  have hr : Function.Injective r := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨x,rfl⟩ := q.ker.mkQ_surjective y
    exact (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_ker.mpr hy)
  have hh (x y) : ∃ z, r z = pureTensor x y := by
    obtain ⟨v,hv⟩ := h x y
    exact ⟨q.ker.mkQ v,hv⟩
  obtain ⟨t,ht⟩ := pure_inverse r hh hr
  have ho : IsOpenMap r := by
    intro D hD
    have he : r '' D = t ⁻¹' D := by
      ext z
      constructor
      · rintro ⟨v,hv,rfl⟩
        change t (r v) ∈ D
        rw [show t (r v) = v from hr (ht _)]
        exact hv
      intro hz
      exact ⟨t z,hz,ht z⟩
    rw [he]
    exact hD.preimage t.continuous
  exact ⟨ht.surjective.comp q.ker.mkQ_surjective,ho.comp q.ker.isOpenMap_mkQ⟩

end BMSZ.Howe.Tensor
