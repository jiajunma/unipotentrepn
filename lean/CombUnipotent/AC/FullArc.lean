import CombUnipotent.AC.TranslateInputs
import CombUnipotent.Analysis.IntegralLeviChart

/-! # Cayley arcs for the full isometry group, keeping the original form -/

noncomputable section
namespace BMSZ.AC.Isometry
open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical Topology ComplexConjugate
open Filter Graded
open Symbols UniversalEnvelopingAlgebra

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- Change the real structure and use the trivial grading. The bilinear
form and the full complex isometry group are definitionally unchanged. -/
def positive (Q : ClassicalSpace V) : ClassicalSpace V where
  ε := Q.ε
  d := 1
  ε_sq := Q.ε_sq
  d_sq := one_mul _
  B := Q.B
  J := Q.d • (Q.L.comp Q.J)
  L := LinearMap.id
  B_swap := Q.B_swap
  J_sq x := by
    change Q.d • Q.L (Q.J (Q.d • Q.L (Q.J x))) = (Q.ε * 1) • x
    rw [map_smulₛₗ,Q.comm,Q.J_sq,map_smul,map_smul,map_smul,Q.L_sq]
    rcases Q.d_cases with h|h <;> simp [h]
  L_sq x := (one_smul ℂ x).symm
  B_J x y := by
    change Q.B (Q.d • Q.L (Q.J x)) (Q.d • Q.L (Q.J y)) = _
    rw [LinearMap.BilinForm.smul_left,LinearMap.BilinForm.smul_right,
      Q.B_L,← mul_assoc,Q.d_sq,one_mul,Q.B_J]
  B_L _ _ := rfl
  comm _ := rfl
  pos x hx := by
    change 0 < (Q.B x (Q.d • Q.L (Q.J x))).re
    rw [LinearMap.BilinForm.smul_right,← Q.L_move]
    exact Q.pos x hx

def asStabilizer (g : Q.isometryGroup) : isotropy (positive Q) 0 :=
  ⟨g.val,⟨g.prop,fun _ ↦ rfl⟩,⟨fun x ↦ by
    rw [S_apply,S_apply,map_smul]
    rfl,fun x ↦ by simp⟩⟩

/-- A path is required only to have rational matrix coefficients and
rational inverse matrix coefficients on a neighbourhood of zero that
also contains the endpoint. Its values off this domain play no role. -/
structure Arc (Q : ClassicalSpace V) where
  r : ℂ → Q.isometryGroup
  domain : Set ℂ
  near : domain ∈ 𝓝 0
  last : (1:ℂ) ∈ domain
  start : r 0 = 1
  forward : RationalEnd domain (fun z ↦ (r z).val.toLinearMap)
  backward : RationalEnd domain (fun z ↦ ((r z)⁻¹).val.toLinearMap)

theorem path [FiniteDimensional ℂ V] (g : Q.isometryGroup) (h : NoMinus g.val) :
    ∃ A : Arc Q, A.r 1 = g := by
  let u := asStabilizer g
  have hu : NoMinus u.val := h
  obtain ⟨r,h₀,h₁,hr,hr'⟩ := CayleyArc.path hu
  let A : Arc Q :=
    { r := fun z ↦ ⟨(r z).val,(r z).prop.1.1⟩
      domain := CayleyArc.domain u
      near := CayleyArc.near_zero hu
      last := CayleyArc.at_one u
      start := Subtype.ext (congrArg (fun v : isotropy (positive Q) 0 ↦ v.val) h₀)
      forward := hr
      backward := hr' }
  exact ⟨A,Subtype.ext (congrArg (fun v : isotropy (positive Q) 0 ↦ v.val) h₁)⟩

end BMSZ.AC.Isometry
