import CombUnipotent.Analysis.SymplecticSumGraded

/-! # Extending a compact transformation from the positive grade -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Module ClassicalSpace
open scoped InnerProductSpace

variable {X Y Z W : Type*}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]
  {P : ClassicalSpace X} {Q : ClassicalSpace Y} {R : ClassicalSpace Z} {D : ClassicalSpace W}


namespace OrthogonalSum
open LinearMap

variable (P)

theorem grade_eigen (x : (Module.End.eigenspace P.S 1)) : P.S x = x := by
  simpa only [one_smul] using Module.End.mem_eigenspace_iff.mp x.property

theorem conjugate_eigen (hd : P.d = -1) (x : (Module.End.eigenspace P.S 1)) : P.S (P.J x) = -P.J x := by
  have h := P.J_S x.val
  rw [grade_eigen,hd,neg_one_smul] at h
  exact (neg_eq_iff_eq_neg.mp h.symm)

theorem grade_decomposition (hd : P.d = -1) (x : X) :
    ∃ u v : (Module.End.eigenspace P.S 1), x = u.val + P.J v := by
  obtain ⟨v,hv⟩ := P.J_surjective (minus P x)
  have h : P.S v = v := by
    apply P.J_injective
    rw [P.J_S,hv,hd,neg_one_smul,S_minus,neg_neg]
  refine ⟨⟨plus P x,?_⟩,⟨v,?_⟩,?_⟩
  · rw [Module.End.mem_eigenspace_iff,one_smul,S_plus]
  · rw [Module.End.mem_eigenspace_iff,one_smul,h]
  · exact (plus_add_minus P x).symm.trans (congrArg (plus P x + ·) hv.symm)

variable (v : Module.End ℂ (Module.End.eigenspace P.S 1))

def extendPart : Module.End ℂ X where
  toFun x := (v (grades P x).1).val
  map_add' x y := by simp
  map_smul' a x := by simp

def extend : Module.End ℂ X :=
  extendPart P v + (P.ε * P.d) • P.J.comp ((extendPart P v).comp P.J)

theorem part_pos (x : (Module.End.eigenspace P.S 1)) : extendPart P v x = v x := by
  exact congrArg (fun y : (Module.End.eigenspace P.S 1) ↦ (v y).val) (show (grades P x).1 = x from
    Subtype.ext (plus_fixed P (grade_eigen P x)))

theorem part_neg (hd : P.d = -1) (x : (Module.End.eigenspace P.S 1)) : extendPart P v (P.J x) = 0 := by
  have h : (grades P (P.J x)).1 = 0 :=
    Subtype.ext (plus_kills P (conjugate_eigen P hd x))
  change (v (grades P (P.J x)).1).val = 0
  rw [h,map_zero]
  rfl

theorem extend_apply (x : X) :
    extend P v x = extendPart P v x + (P.ε * P.d) • P.J (extendPart P v (P.J x)) := rfl

theorem extend_pos (hd : P.d = -1) (x : (Module.End.eigenspace P.S 1)) : extend P v x = v x := by
  rw [extend_apply,part_pos,part_neg P v hd,map_zero,smul_zero,add_zero]

theorem extend_neg (hd : P.d = -1) (x : (Module.End.eigenspace P.S 1)) : extend P v (P.J x) = P.J (v x) := by
  rw [extend_apply,part_neg P v hd,P.J_sq,map_smul,part_pos,map_smulₛₗ]
  rw [show starRingEnd ℂ (P.ε * P.d) = P.ε * P.d from by
    rcases P.ε_cases with h|h <;> simp [h,hd]]
  rw [smul_smul,mul_mul_mul_comm P.ε P.d P.ε P.d,P.ε_sq,P.d_sq,mul_one,one_smul,zero_add]

theorem extend_J (hd : P.d = -1) (x : X) :
    P.J (extend P v x) = extend P v (P.J x) := by
  obtain ⟨a,b,rfl⟩ := grade_decomposition P hd x
  rw [map_add,extend_pos P v hd,extend_neg P v hd,map_add,P.J_sq,
    map_add,P.J_sq,map_add,map_smul,extend_pos P v hd,extend_neg P v hd]

theorem extend_S (hd : P.d = -1) (x : X) :
    P.S (extend P v x) = extend P v (P.S x) := by
  obtain ⟨a,b,rfl⟩ := grade_decomposition P hd x
  rw [map_add,extend_pos P v hd,extend_neg P v hd,map_add,grade_eigen,conjugate_eigen P hd,
    map_add,grade_eigen,conjugate_eigen P hd,map_add,map_neg,extend_pos P v hd,extend_neg P v hd]


end OrthogonalSum
end BMSZ.Analysis.Symplectic
