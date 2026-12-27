import CombUnipotent.Classical.HoweSwap
import CombUnipotent.Analysis.SymplecticHowe

/-! # The direct sum on Howe spaces with the reversed first signature -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Module ClassicalSpace
open scoped InnerProductSpace

variable {X Y Z W : Type*}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]
  {P : ClassicalSpace X} {Q : ClassicalSpace Y} {R : ClassicalSpace Z} {D : ClassicalSpace W}

/-- Coordinates of the ambient defining space as the orthogonal sum
of the opposite of the first space and the second space. -/
structure OrthogonalSum (D : ClassicalSpace W) (Q : ClassicalSpace Y) (R : ClassicalSpace Z) where
  e : W ≃ₗ[ℂ] Y × Z
  form : ∀ x y, D.B x y = Q.opposite.B (e x).1 (e y).1 + R.B (e x).2 (e y).2
  real : ∀ x, e (D.J x) = (Q.J (e x).1,R.J (e x).2)
  quarter : ∀ x, e (D.L x) = (-Q.L (e x).1,R.L (e x).2)

namespace OrthogonalSum

variable (d : OrthogonalSum D Q R) [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]
  [FiniteDimensional ℂ Z] [FiniteDimensional ℂ W]
  (a : P.IsHoweDual Q) (b : R.IsHoweDual P) (c : D.IsHoweDual P)
  (f : X →ₗ[ℂ] Y) (g : Z →ₗ[ℂ] X)

def combine : ((X →ₗ[ℂ] Y) × (Z →ₗ[ℂ] X)) →ₗ[ℂ] (W →ₗ[ℂ] X) where
  toFun t := ((P.bilAdjoint Q t.1).comp (LinearMap.fst ℂ Y Z) +
    t.2.comp (LinearMap.snd ℂ Y Z)).comp d.e.toLinearMap
  map_add' u v := by
    ext x
    simp [add_add_add_comm]
  map_smul' u v := by
    ext x
    simp [smul_add]

omit [FiniteDimensional ℂ Y] [FiniteDimensional ℂ Z] [FiniteDimensional ℂ W] in
theorem apply (x : W) :
    d.combine (P := P) (f,g) x = P.bilAdjoint Q f (d.e x).1 + g (d.e x).2 := rfl

omit [FiniteDimensional ℂ Y] [FiniteDimensional ℂ Z] [FiniteDimensional ℂ W] in
theorem real_combine :
    D.homJ P (d.combine (P := P) (f,g)) = d.combine (P := P) (P.homJ Q f,R.homJ P g) := by
  ext x
  obtain ⟨z,rfl⟩ := D.J_surjective x
  rw [homJ_apply_J,apply,apply,d.real,P.bilAdjoint_homJ]
  change P.J _ = Q.homJ P (P.bilAdjoint Q f) (Q.J _) + R.homJ P g (R.J _)
  rw [homJ_apply_J,homJ_apply_J,map_add]

omit [FiniteDimensional ℂ Y] [FiniteDimensional ℂ Z] [FiniteDimensional ℂ W] in
include a in
theorem quarter_combine :
    D.homL P (d.combine (P := P) (f,g)) = d.combine (P := P) (P.homL Q f,R.homL P g) := by
  ext x
  rw [homL_apply,apply,apply,d.quarter,P.bilAdjoint_homL Q a,map_add]
  rfl

def back : X →ₗ[ℂ] W :=
  d.e.symm.toLinearMap.comp (f.prod (R.bilAdjoint P g))

omit [FiniteDimensional ℂ Y] in
include a in
theorem adjoint :
    D.bilAdjoint P (d.combine (P := P) (f,g)) = d.back (P := P) f g := by
  symm
  apply D.bilAdjoint_unique
  intro z x
  rw [apply,d.form,show d.e (d.back (P := P) f g x) = (f x,R.bilAdjoint P g x) from
    d.e.apply_symm_apply _,LinearMap.map_add,LinearMap.add_apply]
  rw [P.bilAdjoint_spec_left Q a,← R.bilAdjoint_spec]
  rfl

omit [FiniteDimensional ℂ Y] in
include a b c in
theorem form_combine (u : X →ₗ[ℂ] Y) (v : Z →ₗ[ℂ] X) :
    D.homB P (d.combine (P := P) (f,g)) (d.combine (P := P) (u,v)) =
      P.homB Q f u + R.homB P g v := by
  have e : (d.combine (P := P) (u,v)).comp (d.back (P := P) f g) =
      (P.bilAdjoint Q u).comp f + v.comp (R.bilAdjoint P g) := by
    ext x
    rw [LinearMap.comp_apply,apply,show d.e (d.back (P := P) f g x) =
      (f x,R.bilAdjoint P g x) from d.e.apply_symm_apply _]
    rfl
  have h : D.d = R.d := c.symm.d_eq.trans b.symm.d_eq.symm
  rw [homB_apply,LinearMap.trace_comp_comm',d.adjoint a,e,map_add,mul_add,h,b.symm.d_eq,neg_mul,← P.homB_apply,P.homB_swap Q a f u,neg_neg,R.homB_apply,
    LinearMap.trace_comp_comm']
  rw [b.symm.d_eq]

omit [FiniteDimensional ℂ Y] in
include a b c in
theorem metric_combine (u : X →ₗ[ℂ] Y) (v : Z →ₗ[ℂ] X) :
    (D.howeSpace P c).h (d.combine (P := P) (f,g)) (d.combine (P := P) (u,v)) =
      (P.howeSpace Q a).h f u + (R.howeSpace P b).h g v := by
  change D.homB P (D.homL P _) (D.homJ P _) = _
  rw [d.quarter_combine a,d.real_combine,d.form_combine a b c]
  rfl

/-- The block formula for the action of an element on a defining space. -/
def Diagonal (r : D.realGroup) (p : Q.realGroup) (q : R.realGroup) : Prop :=
  ∀ x, d.e (r.val x) = (p.val (d.e x).1,q.val (d.e x).2)

omit [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y] [FiniteDimensional ℂ Z]
  [FiniteDimensional ℂ W] in
theorem Diagonal.inverse {r : D.realGroup} {p : Q.realGroup} {q : R.realGroup}
    (hs : d.Diagonal r p q) (x : W) :
    d.e (r.val.symm x) = (p.val.symm (d.e x).1,q.val.symm (d.e x).2) := by
  obtain ⟨y,rfl⟩ := r.val.surjective x
  rw [r.val.symm_apply_apply,hs]
  simp

omit [FiniteDimensional ℂ Y] [FiniteDimensional ℂ Z] [FiniteDimensional ℂ W] in
theorem equivariant {r : D.realGroup} {p : Q.realGroup} {q : R.realGroup}
    (hs : d.Diagonal r p q) (s : P.realGroup) :
    howeAction (r.val,s.val) (d.combine (P := P) (f,g)) =
      d.combine (P := P) (howeAction (s.val,p.val) f,howeAction (q.val,s.val) g) := by
  ext x
  rw [howeAction_apply,apply,apply,hs.inverse d,P.bilAdjoint_howeAction Q s.property.1
    p.property.1,map_add]
  rfl

end OrthogonalSum
end BMSZ.Analysis.Symplectic
