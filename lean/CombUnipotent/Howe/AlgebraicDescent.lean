import CombUnipotent.Howe.AlgebraicArrows

/-!
# The universal property of the full algebraic quotient
-/

noncomputable section
namespace BMSZ.AC.Model
open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {Y U Z' : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z'] [Module ℂ Z']

variable {Z : Model s t α β b} {M : HC s X} {T : HC t (Z.Full M)} {N : HC t Y}

namespace AlgebraicJoint
variable (f : Z.AlgebraicJoint M N)

theorem kills_relations : Z.relations M ≤ (TensorProduct.lift f.val).ker := by
  apply Submodule.span_le.mpr
  rintro _ (⟨A,p,x,rfl⟩|⟨g,p,x,rfl⟩)
  · rw [SetLike.mem_coe,LinearMap.mem_ker,map_add,TensorProduct.lift.tmul,TensorProduct.lift.tmul,
      f.laws.sourceLie,neg_add_cancel]
  rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,TensorProduct.lift.tmul,TensorProduct.lift.tmul,
    f.laws.source]
  have e : M.K g⁻¹ (M.K g x) = x := by
    change (M.K g⁻¹ * M.K g) x = x
    rw [← map_mul,inv_mul_cancel,map_one]
    rfl
  rw [e,sub_self]

def descent : Z.Full M →ₗ[ℂ] Y :=
  (Z.relations M).liftQ (TensorProduct.lift f.val) f.kills_relations

theorem descent_apply (p : Pol ι) (x : X) : f.descent (Z.q M p x) = f.val p x := by
  rw [descent,q_apply,Submodule.mkQ_apply,Submodule.liftQ_apply,TensorProduct.lift.tmul]

theorem descent_respects (h : Z.Realizes M T) : T.Respects N f.descent := by
  constructor
  · intro k
    have e : f.descent.comp (T.K k) = (N.K k).comp f.descent := by
      apply Z.on_classes M
      intro p x
      rw [LinearMap.comp_apply,LinearMap.comp_apply,← Z.q_target M h,
        descent_apply,descent_apply,f.laws.target]
    exact DFunLike.congr_fun e
  intro A
  have e : f.descent.comp (T.D A) = (N.D A).comp f.descent := by
    apply Z.on_classes M
    intro p x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← Z.q_targetLie M h,
      descent_apply,descent_apply,f.laws.targetLie]
  exact DFunLike.congr_fun e

end AlgebraicJoint

variable (Z M) (h : Z.Realizes M T) (N₁ : HC t Y)

include h in
def joint_equiv : T.arrows N₁ ≃ₗ[ℂ] Z.AlgebraicJoint M N₁ where
  __ := Z.joint_of_arrow M N₁ h
  invFun f := ⟨f.descent,f.descent_respects h⟩
  left_inv f := by
    apply Subtype.ext
    apply Z.on_classes M
    intro p x
    exact (Z.joint_of_arrow M N₁ h f).descent_apply p x
  right_inv f := Subtype.ext (LinearMap.ext fun p ↦ LinearMap.ext (f.descent_apply p))

theorem joint_equiv_apply (f : T.arrows N₁) (p : Pol ι) (x : X) :
    (Z.joint_equiv M h N₁ f).val p x = f.val (Z.q M p x) := rfl

include h in
theorem simple_quotient_iff (hn : N₁.Irreducible) :
    (∃ f : Z.AlgebraicJoint M N₁, f ≠ 0) ↔
      ∃ q : Z.Full M →ₗ[ℂ] Y, T.Respects N₁ q ∧ Function.Surjective q := by
  let E := Z.joint_equiv M h N₁
  constructor
  · rintro ⟨f,hf⟩
    have he : E.symm f ≠ 0 := fun e ↦ hf (E.symm.injective (e.trans (map_zero E.symm).symm))
    exact ⟨_,T.arrow_laws N₁ _,HC.arrow_onto hn _ he⟩
  rintro ⟨q,hq,ho⟩
  have := hn.1
  obtain ⟨x,hx⟩ := exists_ne (0 : Y)
  obtain ⟨y,rfl⟩ := ho x
  refine ⟨E ⟨q,hq⟩,fun e ↦ hx ?_⟩
  have hz := E.injective (e.trans (map_zero E).symm)
  exact DFunLike.congr_fun (congrArg Subtype.val hz) y

end BMSZ.AC.Model
