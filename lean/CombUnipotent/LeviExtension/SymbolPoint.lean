import CombUnipotent.LeviExtension.LiftLieSpan

/-! # The scaled operator module at the semisimple point -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactLift
open Columns Module

variable {Y Z : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y]
  [IsScalarTower ℂ Plane Y] [AddCommGroup Z] [Module ℂ Z] (D : Z →ₗ[ℂ] End Plane Y)


/-- Relations at the point with filtration parameter zero and split
parameter one. -/
def pointRelations (Y : Type) [AddCommGroup Y] [Module Plane Y] : Submodule Plane Y :=
  (scalar Y t).range ⊔ (scalar Y (s - 1)).range

omit [Module ℂ Y] [IsScalarTower ℂ Plane Y] in
theorem mem_point {x : Y} :
    x ∈ pointRelations Y ↔ ∃ y z : Y, t • y + (s - 1) • z = x := by
  rw [pointRelations,Submodule.mem_sup]
  constructor
  · rintro ⟨_,⟨y,rfl⟩,_,⟨z,rfl⟩,e⟩
    exact ⟨y,z,e⟩
  · rintro ⟨y,z,rfl⟩
    exact ⟨_,⟨y,rfl⟩,_,⟨z,rfl⟩,rfl⟩

theorem point_stable : Preserves D (pointRelations Y) := by
  intro a x hx
  obtain ⟨y,z,rfl⟩ := mem_point.mp hx
  exact mem_point.mpr ⟨D a y,D a z,by rw [map_add,map_smul,map_smul]⟩

def relations := overPart D (point_stable D)

abbrev symbolPoint := Y ⧸ relations D

theorem point_eq (x y : Y) :
    (relations D).mkQ x = (relations D).mkQ y ↔
      ∃ u v : Y, t • u + (s - 1) • v = x - y := by
  rw [← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact mem_point

theorem point_eval {ι : Type} (π : Y →ₗ[Plane] (ι → Plane)) {x y : Y}
    (h : (relations D).mkQ x = (relations D).mkQ y) (i : ι) :
    MvPolynomial.eval ![0,1] (π x i) = MvPolynomial.eval ![0,1] (π y i) := by
  obtain ⟨u,v,hv⟩ := (point_eq D _ _).mp h
  rw [← sub_eq_zero,← map_sub,← Pi.sub_apply,← map_sub,← hv]
  simp [Pi.add_apply,Pi.smul_apply,t,s]

end BMSZ.Theory.LeviExtension.CompactLift
