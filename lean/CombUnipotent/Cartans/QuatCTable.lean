import CombUnipotent.Cartans.QuatModels
import CombUnipotent.Cartans.FamilyRows

/-! # The quaternionic symplectic parameter and representative comparison -/

noncomputable section

namespace BMSZ.Counting.CartanQ
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp
open scoped Classical

open Cartans Orbit
namespace CShape
variable {xs : DualPart} {p q : ℕ} {H : Type} [Group H]
  (h : DualOrbit xs (root .Cstar)) (i : Branch) (D : H ≃* integralPair xs .Cstar)

def table (p q : ℕ) : OrbitTable H :=
  letI := Fintype.ofFinite (Shapes h p q)
  Rows.table ((incl h i).comp D.toMonoidHom) ((incl_inj h i).comp D.injective)
    (CShape.line (u := half h) (G := AxisG xs .Cstar) (p := p) (q := q))
    CShape.square

def alignment (x : Shapes h p q) :
    RowChange D ((table h i D p q).row x) (model h i x) where
  ambient := x.ambient
  integral _ := rfl
  base := 1
  small := (Rows.index CShape.line x).symm.toEquiv
  square a := by
    let f := Rows.index CShape.line x
    obtain ⟨y,rfl⟩ := f.surjective a
    let M := lineC (half h) x.t x.s x.r
    rw [one_mul,mul_one]
    change M.incl (f.symm (f y)) =
      x.ambient (x.ambient.symm (M.incl y))
    rw [MulEquiv.symm_apply_apply,MulEquiv.apply_symm_apply]
  sign _ := rfl

variable (hz : Form xs .Cstar (p,q))

include hz in
theorem index_total : p+q = 2*(2*half h + rankG xs .Cstar) := by
  rw [twice_half h (Or.inl rfl)]
  exact CartanD.total h hz rfl

def family (hz : Form xs .Cstar (p,q)) (hf : Fits xs .Cstar (p,q)) :
    Family D (table h i D p q).row (modelRow h i (p-2*half h,q-2*half h)) := by
  have hw : 2*half h ≤ p ∧ 2*half h ≤ q := by
    rw [twice_half h (Or.inl rfl),rankB_eq h]
    exact hf
  let f : Shapes h p q ≃ _ := indices (index_total h hz) hw
  refine Family.full f ?_
  intro x
  exact ⟨_,model_eq h i x,⟨alignment h i D x⟩⟩

include hz in
theorem parameters : (table h i D p q).Parameters D h i (p,q) := by
  have he : 2*half h = nb xs .Cstar := (twice_half h (Or.inl rfl)).trans (rankB_eq h)
  by_cases hf : Fits xs .Cstar (p,q)
  · have hr : reduced xs .Cstar (p,q) = (p-2*half h,q-2*half h) := by rw [he]; rfl
    rw [OrbitTable.Parameters,ite_eq_left hf,hr]
    let F := family h i D hz hf
    exact ⟨F.place,F.matching⟩
  · rw [OrbitTable.Parameters,ite_eq_right hf]
    change IsEmpty (Shapes h p q)
    exact ⟨fun x ↦ hf (by rw [Fits,← he]; exact x.fits)⟩

include hz in
theorem representatives : (table h i D p q).Representatives D h i (p,q) :=
  (parameters h i D hz).representatives

include hz in
theorem sources : (table h i D p q).Sources D h i (p,q) :=
  (parameters h i D hz).sources

end CShape

end BMSZ.Counting.CartanQ
