import CombUnipotent.LeviExtension.JointAction

/-! # Complex points and finite generation of the joint module -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis.SectionTen.Moment Module MvPolynomial
open scoped Classical

variable (U V : Type) [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

variable (M : Type) [AddCommGroup M] [Module ℂ M] [Module (Poly U) M]
    [IsScalarTower ℂ (Poly U) M]

attribute [local instance] jointModule joint_tower

def pairPoint (x : End ℂ U) (y : End ℂ V) : PrimeSpectrum (JointRing U V) :=
  ⟨RingHom.ker (pairEval x y),RingHom.ker_isPrime _⟩

theorem zero_point (x : End ℂ U) :
    pairPoint U V x 0 = primeOver (project U V) (point x) :=
  PrimeSpectrum.ext (zero_ideal x)

omit [IsScalarTower ℂ (Poly U) M] in
theorem joint_point_iff (x : End ℂ U) (y : End ℂ V) :
    pairPoint U V x y ∈ support (JointRing U V) M ↔
      y = 0 ∧ point x ∈ support (Poly U) M := by
  constructor
  · intro h
    have hy : y = 0 := by
      apply (Module.forall_dual_apply_eq_zero_iff ℂ y).mp
      intro b
      have e : X (Sum.inr b) ∈ (pairPoint U V x y).asIdeal := by
        obtain ⟨q,_,he⟩ := (joint_support U V M).le h
        rw [← he]
        change project U V (X (Sum.inr b)) ∈ q.asIdeal
        rw [project_right]
        exact q.asIdeal.zero_mem
      change X (Sum.inr b) ∈ RingHom.ker (pairEval x y) at e
      simpa [RingHom.mem_ker,pairEval] using e
    subst y
    rw [zero_point] at h
    exact ⟨rfl,((joint_descent U V M).on_prime (point x)).mp h⟩
  rintro ⟨rfl,h⟩
  rw [zero_point]
  exact ((joint_descent U V M).on_prime (point x)).mpr h

omit [IsScalarTower ℂ (Poly U) M] [Module ℂ M] in
theorem joint_finite [Module.Finite (Poly U) M] : Module.Finite (JointRing U V) M := by
  let σ : Poly U →+* JointRing U V := (rename Sum.inl).toRingHom
  let f : M →ₛₗ[σ] M := {
    toFun := id
    map_add' := fun _ _ ↦ rfl
    map_smul' := by
      intro u x
      change u • x = rename (Sum.inl : Coordinate U → Coordinate U ⊕ Coordinate V) u • x
      rw [joint_smul,section_project] }
  exact Module.Finite.of_surjective f Function.surjective_id

end BMSZ.Theory.LeviExtension
