import CombUnipotent.LeviExtension.JointRing
import CombUnipotent.LeviExtension.Principal

/-! # The joint polynomial action on a graded module -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis.SectionTen.Moment Module MvPolynomial
open scoped Classical

variable (U V : Type) [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

variable (M : Type) [AddCommGroup M] [Module ℂ M] [Module (Poly U) M]
    [IsScalarTower ℂ (Poly U) M]

/-- Give the graded vector space the joint symbol action. -/
@[instance_reducible] def jointModule : Module (JointRing U V) M :=
  Module.compHom M (project U V).toRingHom

attribute [local instance] jointModule

omit [Module ℂ M] [IsScalarTower ℂ (Poly U) M] in
theorem joint_smul (f : JointRing U V) (x : M) :
    f • x = project U V f • x := rfl

theorem joint_tower : IsScalarTower ℂ (JointRing U V) M := by
  constructor
  intro c a x
  rw [joint_smul,map_smul,smul_assoc,joint_smul]

attribute [local instance] joint_tower

omit [IsScalarTower ℂ (Poly U) M] in
theorem joint_descent : Descent (project U V) (LinearEquiv.refl ℂ M) :=
  ⟨project_onto U V,fun _ _ ↦ rfl⟩

omit [IsScalarTower ℂ (Poly U) M] in
theorem joint_support :
    support (JointRing U V) M = primeOver (project U V) '' support (Poly U) M :=
  (joint_descent U V M).support_image

omit [Module ℂ M] [IsScalarTower ℂ (Poly U) M] in
theorem joint_left (a : Coordinate U) (x : M) :
    X (R := ℂ) (Sum.inl (β := Coordinate V) a) • x = X (R := ℂ) a • x := by
  rw [joint_smul,project_left]

omit [Module ℂ M] [IsScalarTower ℂ (Poly U) M] in
theorem joint_right (b : Coordinate V) (x : M) :
    X (R := ℂ) (Sum.inr (α := Coordinate U) b) • x = 0 := by
  rw [joint_smul,project_right,zero_smul]

end BMSZ.Theory.LeviExtension
