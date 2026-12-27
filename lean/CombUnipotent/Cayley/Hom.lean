import CombUnipotent.Cayley.Matrices

/-! # Constructing the Lie algebra homomorphism of (9.5) from a normal triple -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

namespace Normal

variable {C : ClassicalSpace V} (t : Normal C)

attribute [local instance 100] LieRing.ofAssociativeRing

def action (x : Sl) := x.val 0 0 • t.H + x.val 0 1 • t.E + x.val 1 0 • t.F

theorem act_mat (a b c : ℂ) :
    t.action (Sl.mat a b c) = a • t.H + b • t.E + c • t.F := rfl

theorem act_lie (x y : Sl) : t.action ⁅x,y⁆ = ⁅t.action x,t.action y⁆ := by
  have he : ⁅t.H,t.E⁆ = (2:ℂ) • t.E := t.he
  have hf : ⁅t.H,t.F⁆ = -(2:ℂ) • t.F := t.hf
  have ef : ⁅t.E,t.F⁆ = t.H := t.ef
  rw [← Sl.entries x,← Sl.entries y,Sl.bracket,act_mat,act_mat,act_mat]
  simp only [lie_add,add_lie,smul_lie,lie_smul,lie_self,← lie_skew t.E t.H,
    ← lie_skew t.F t.H,← lie_skew t.F t.E,he,hf,ef]
  module

def hom : Sl →ₗ⁅ℂ⁆ Module.End ℂ V where
  toFun := t.action
  map_add' x y := by simp [action,add_smul]; abel
  map_smul' a x := by
    simp [action,smul_add,smul_smul]
  map_lie' := fun {_ _} ↦ t.act_lie _ _

theorem hom_apply (x : Sl) : t.hom x = t.action x := rfl

theorem map_X : t.hom Sl.X = t.X := by
  rw [hom_apply,Sl.X,act_mat,one_smul]
  rfl

theorem map_e : t.hom Sl.e = imaginary t.E := by
  simp [hom_apply,Sl.e,act_mat,imaginary]

theorem skew (x : Sl) : t.hom x ∈ C.g :=
  C.g.add_mem (C.g.add_mem (C.g.smul_mem _ t.h.skew) (C.g.smul_mem _ t.e.skew))
    (C.g.smul_mem _ t.f.skew)

theorem real (x : Sl) (v : V) : C.J (t.hom x v) = t.hom (Sl.bar x) (C.J v) := by
  rw [hom_apply,hom_apply,Sl.bar,act_mat,action]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smulₛₗ,t.h.real v,
    t.e.real v,t.f.real v]

theorem cartan (x : Sl) (v : V) : C.L (t.hom x v) = t.hom (Sl.theta x) (C.L v) := by
  rw [hom_apply,hom_apply,Sl.theta,act_mat,action]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,t.lh,t.le,t.lf,
    neg_smul,smul_neg,LinearMap.neg_apply]
  abel

end Normal

end BMSZ.Cayley
