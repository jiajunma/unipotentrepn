import CombUnipotent.Howe.AlgebraicLabels

/-!
# Bijection on the two projections of algebraic paired occurrence
-/

noncomputable section
namespace BMSZ.AC.Model
open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {Y U Z' : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z'] [Module ℂ Z']

variable (Z : Model s t α β b) (hs : ClassicalCover s) (ht : ClassicalCover t)

def pairedSources : Set (SimpleLabel s) := {x | ∃ y, Z.partners x y}

def pairedTargets : Set (SimpleLabel t) := {y | ∃ x, Z.partners x y}

include hs ht in
def algebraicGraph : Z.pairedSources ≃ Z.pairedTargets where
  toFun x := ⟨x.prop.choose,x.val,x.prop.choose_spec⟩
  invFun y := ⟨y.prop.choose,y.val,y.prop.choose_spec⟩
  left_inv x := Subtype.ext (Z.unique_left hs ht
    (show ∃ u, Z.partners u x.prop.choose from ⟨x.val,x.prop.choose_spec⟩).choose_spec
    x.prop.choose_spec)
  right_inv y := Subtype.ext (Z.unique_right hs ht
    (show ∃ v, Z.partners y.prop.choose v from ⟨y.val,y.prop.choose_spec⟩).choose_spec
    y.prop.choose_spec)

theorem algebraicGraph_iff (x : Z.pairedSources) (y : Z.pairedTargets) :
    Z.algebraicGraph hs ht x = y ↔ Z.partners x.val y.val := by
  constructor
  · rintro rfl
    exact x.prop.choose_spec
  exact fun h ↦ Subtype.ext (Z.unique_right hs ht x.prop.choose_spec h)

include hs ht in
theorem pairedSources_iff
    (hv : Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature)
    (A : SimpleObject s) :
    A.tag ∈ Z.pairedSources ↔ Z.PolynomialOccurs A.rep := by
  rw [Z.polynomial_occurrence hs ht A.rep hv A.simple]
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨B,rfl⟩ := Quotient.exists_rep y
    exact ⟨_,_,_,B.rep,B.simple,h⟩
  rintro ⟨Y,_,_,N,hn,h⟩
  let B : SimpleObject t := { carrier := Y, rep := N, simple := hn }
  exact ⟨B.tag,h⟩

end BMSZ.AC.Model
