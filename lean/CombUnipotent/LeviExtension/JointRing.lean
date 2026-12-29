import CombUnipotent.LeviExtension.Fibres

/-! # Evaluation on the zero section of the product symbol space -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis.SectionTen.Moment Module MvPolynomial
open scoped Classical

variable (U V : Type) [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

abbrev JointRing := MvPolynomial (Coordinate U ⊕ Coordinate V) ℂ

def project : JointRing U V →ₐ[ℂ] Poly U := aeval (Sum.elim X (fun _ ↦ 0))

@[simp] theorem project_left (a : Coordinate U) :
    project U V (X (.inl a)) = X a := by simp [project]

@[simp] theorem project_right (b : Coordinate V) :
    project U V (X (.inr b)) = 0 := by simp [project]

theorem section_project (f : Poly U) :
    project U V (rename (Sum.inl : Coordinate U → Coordinate U ⊕ Coordinate V) f) = f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [project]
  | add f g hf hg => rw [map_add,map_add,hf,hg]
  | mul_X f x hf => rw [map_mul,map_mul,rename_X,hf,project_left]

theorem project_onto : Function.Surjective (project U V) :=
  fun f ↦ ⟨_,section_project U V f⟩

variable {U V}

def pairEval (x : End ℂ U) (y : End ℂ V) : JointRing U V →+* ℂ :=
  eval (Sum.elim (fun a ↦ a x) (fun b ↦ b y))

theorem zero_eval (x : End ℂ U) (f : JointRing U V) :
    pairEval x (0 : End ℂ V) f = ev x (project U V f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [project,pairEval,ev]
  | add f g hf hg => rw [map_add,map_add,map_add,hf,hg]
  | mul_X f a hf =>
    rw [map_mul,map_mul,map_mul,hf]
    cases a <;> simp [pairEval,ev]

theorem zero_ideal (x : End ℂ U) :
    RingHom.ker (pairEval x (0 : End ℂ V)) =
      (point x).asIdeal.comap (project U V).toRingHom := by
  ext f
  rw [RingHom.mem_ker,zero_eval]
  rfl

end BMSZ.Theory.LeviExtension
