import CombUnipotent.Cayley.Hom

/-! # Equivalence of normal triples with compatible sl₂ homomorphisms -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Exactly the image and reality conditions of (9.5). -/
structure Compatible (C : ClassicalSpace V) (ρ : Sl →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop where
  skew : ∀ x, ρ x ∈ C.g
  real : ∀ x v, C.J (ρ x v) = ρ (Sl.bar x) (C.J v)
  cartan : ∀ x v, C.L (ρ x v) = ρ (Sl.theta x) (C.L v)

variable {C : ClassicalSpace V} {ρ : Sl →ₗ⁅ℂ⁆ Module.End ℂ V}

theorem Normal.compatible (t : Normal C) : Compatible C t.hom :=
  ⟨t.skew,t.real,t.cartan⟩

namespace Sl

theorem bar_H : bar H = H := by simp [bar,H,mat]
theorem bar_E : bar E = E := by simp [bar,E,mat]
theorem bar_F : bar F = F := by simp [bar,F,mat]
theorem theta_H : theta H = -H := by apply ext3 <;> simp [theta,H,mat]
theorem theta_E : theta E = -F := by apply ext3 <;> simp [theta,E,F,mat]
theorem theta_F : theta F = -E := by apply ext3 <;> simp [theta,E,F,mat]

end Sl

namespace Compatible

variable (h : Compatible C ρ)

def triple : Normal C where
  H := ρ Sl.H
  E := ρ Sl.E
  F := ρ Sl.F
  ef := by rw [← Ring.lie_def,← ρ.map_lie,Sl.ef]
  he := by rw [← Ring.lie_def,← ρ.map_lie,Sl.he,map_smul]
  hf := by rw [← Ring.lie_def,← ρ.map_lie,Sl.hf,map_smul]
  h := ⟨h.skew _,fun x ↦ by rw [h.real,Sl.bar_H]⟩
  e := ⟨h.skew _,fun x ↦ by rw [h.real,Sl.bar_E]⟩
  f := ⟨h.skew _,fun x ↦ by rw [h.real,Sl.bar_F]⟩
  lh x := by rw [h.cartan,Sl.theta_H,map_neg,LinearMap.neg_apply]
  le x := by rw [h.cartan,Sl.theta_E,map_neg,LinearMap.neg_apply]
  lf x := by rw [h.cartan,Sl.theta_F,map_neg,LinearMap.neg_apply]

theorem recover : h.triple.hom = ρ := by
  ext x
  rw [← Sl.entries x,Normal.hom_apply,Normal.act_mat]
  conv_rhs => rw [Sl.expansion,map_add,map_add,map_smul,map_smul,map_smul]
  rfl

end Compatible

theorem Normal.ext {s t : Normal C} (h : s.H = t.H) (e : s.E = t.E) (f : s.F = t.F) :
    s = t := by
  cases s
  cases t
  congr

def normalEquiv (C : ClassicalSpace V) :
    Normal C ≃ {ρ : Sl →ₗ⁅ℂ⁆ Module.End ℂ V // Compatible C ρ} where
  toFun t := ⟨t.hom,t.compatible⟩
  invFun p := p.prop.triple
  left_inv t := by
    have h : t.hom Sl.H = t.H := by simp [Normal.hom_apply,Sl.H,Normal.act_mat]
    have e : t.hom Sl.E = t.E := by simp [Normal.hom_apply,Sl.E,Normal.act_mat]
    have f : t.hom Sl.F = t.F := by simp [Normal.hom_apply,Sl.F,Normal.act_mat]
    exact Normal.ext h e f
  right_inv p := Subtype.ext p.prop.recover

end BMSZ.Cayley
