import CombUnipotent.Analysis.NativeDenseExtension
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Extension of a map specified by separating slices

A representation by actual vectors is required on a dense linear
subspace only. Uniform seminorm bounds on those representatives give
a continuous extension to the whole domain. The slice equations
survive the extension by continuity.
-/

noncomputable section
namespace BMSZ.Howe

variable {E Z Y I : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [IsUniformAddGroup E] [ContinuousSMul ℂ E]
  [AddCommGroup Z] [Module ℂ Z] [UniformSpace Z] [IsUniformAddGroup Z]
  [PolynormableSpace ℂ Z] [T2Space Z] [CompleteSpace Z]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [T2Space Y]

theorem dense_slices (D : Submodule ℂ E) (hd : Dense (D : Set E))
    (M : I → Z →L[ℂ] Y) (B : I → E →L[ℂ] Y)
    (hm : ∀ z v, (∀ i, M i z = M i v) → z = v)
    (he : ∀ x ∈ D, ∃ z, ∀ i, M i z = B i x)
    (hb : ∀ p : Seminorm ℂ Z, Continuous p → ∃ r : Seminorm ℂ E, Continuous r ∧
      ∀ x ∈ D, ∀ z, (∀ i, M i z = B i x) → p z ≤ r x) :
    ∃ T : E →L[ℂ] Z, ∀ x i, M i (T x) = B i x := by
  have : IsUniformAddGroup D := D.toAddSubgroup.isUniformAddGroup
  choose f hf using fun x : D ↦ he x.val x.property
  let L : D →ₗ[ℂ] Z :=
    { toFun := f
      map_add' := by
        intro x y
        apply hm
        intro i
        rw [hf,map_add,hf,hf,Submodule.coe_add,map_add]
      map_smul' := by
        intro c x
        apply hm
        intro i
        rw [RingHom.id_apply,hf,map_smul,hf,Submodule.coe_smul_of_tower,map_smul] }
  have hc : Continuous L := by
    apply (PolynormableSpace.withSeminorms ℂ Z).continuous_of_continuous_comp
    intro p
    obtain ⟨r,hr,h⟩ := hb p.val p.property
    exact Seminorm.continuous_of_le (q := r.comp D.subtype)
      (hr.comp continuous_subtypeVal) (fun x ↦ h x.val x.property (f x) (hf x))
  let R : D →L[ℂ] Z := ⟨L,hc⟩
  have hi : DenseRange D.subtypeL := by
    intro x
    refine closure_mono ?_ (hd x)
    intro y hy
    exact ⟨⟨y,hy⟩,rfl⟩
  have hu : IsUniformInducing D.subtypeL := isUniformEmbedding_subtypeVal.isUniformInducing
  let T := R.extend D.subtypeL
  refine ⟨T,fun x i ↦ hi.induction_on (p := fun y ↦ M i (T y) = B i y) x
    (isClosed_eq ((M i).continuous.comp T.continuous) (B i).continuous) (fun v ↦ ?_)⟩
  rw [show T (D.subtypeL v) = R v from R.extend_eq hi hu _]
  exact hf v i

end BMSZ.Howe
