import CombUnipotent.Cartans.QuatModels
import CombUnipotent.Cartans.FamilyRows

/-! # The quaternionic orthogonal parameter and representative comparison -/

noncomputable section

namespace BMSZ.Counting.CartanQ
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp
open scoped Classical

open Cartans Orbit
namespace DShape
variable {xs : DualPart} {p q : ℕ} {H : Type} [Group H]
  (h : DualOrbit xs (root .Dstar)) (i : Branch) (D : H ≃* integralPair xs .Dstar)

def table : OrbitTable H :=
  letI := Fintype.ofFinite (Shapes h)
  Rows.table ((incl h i).comp D.toMonoidHom) ((incl_inj h i).comp D.injective)
    (DShape.line (u := half h) (G := AxisG xs .Dstar))
    DShape.square

def alignment (x : Shapes h) :
    RowChange D ((table h i D).row x) (model h i x) where
  ambient := x.ambient
  integral _ := rfl
  base := 1
  small := (Rows.index DShape.line x).symm.toEquiv
  square a := by
    let f := Rows.index DShape.line x
    obtain ⟨y,rfl⟩ := f.surjective a
    let M := lineD (half h) x.t x.k
    rw [one_mul,mul_one]
    change M.incl (f.symm (f y)) =
      x.ambient (x.ambient.symm (M.incl y))
    rw [MulEquiv.symm_apply_apply,MulEquiv.apply_symm_apply]
  sign _ := rfl


variable (hz : Form xs .Dstar (p,q))

include h hz in
theorem balanced : Fits xs .Dstar (p,q) ∧
    reduced xs .Dstar (p,q) = signature xs .Dstar := by
  have hd := CartanD.total h hz rfl
  rw [rankB_eq h] at hd
  have he : p = q := hz.allowed
  refine ⟨⟨?_,?_⟩,Prod.ext ?_ ?_⟩
  · change nb xs .Dstar ≤ p
    omega
  · change nb xs .Dstar ≤ q
    omega
  · change p - nb xs .Dstar = rankG xs .Dstar
    omega
  · change q - nb xs .Dstar = rankG xs .Dstar
    omega

def family : Family D (table h i D).row (modelRow h i (signature xs .Dstar)) := by
  refine Family.full (indices (half h) (AxisG xs .Dstar)) ?_
  intro x
  exact ⟨_,model_eq h i x,⟨alignment h i D x⟩⟩

include hz in
theorem parameters : (table h i D).Parameters D h i (p,q) := by
  obtain ⟨hf,hr⟩ := balanced h hz
  rw [OrbitTable.Parameters,ite_eq_left hf,hr]
  let F := family h i D
  exact ⟨F.place,F.matching⟩

include hz in
theorem representatives : (table h i D).Representatives D h i (p,q) :=
  (parameters h i D hz).representatives

include hz in
theorem sources : (table h i D).Sources D h i (p,q) :=
  (parameters h i D hz).sources

end DShape

end BMSZ.Counting.CartanQ
