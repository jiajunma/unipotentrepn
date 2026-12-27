import CombUnipotent.Theory.GoodParameterPosition

/-! # The smooth category attached to one real form -/

noncomputable section

namespace BMSZ.Theory.GoodParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower
open GoodCoinvariant Analysis.SectionTen.Moment.Cycle.Stabilizer
open FamilyBounds

open Analysis.SectionTen InducedUnitary

namespace RealForm
variable {D : LocalData} {M : Models} {s : Kind} {z : Signs}
  (F : RealForm D M s z)

/-- Properties of the ordinary Casselman–Wallach category on a real
form. They are independent of both the partition and the marked cycle. -/
structure Smoothness : Prop where
  poly : ∀ X ∈ (M.atlas s z).cw, PolynormableSpace ℂ X.V
  count : ∀ X ∈ (M.atlas s z).cw, FirstCountableTopology X.V
  complete : ∀ X ∈ (M.atlas s z).cw, @CompleteSpace X.V (IsTopologicalAddGroup.rightUniformSpace _)
  strong : ∀ X ∈ (M.atlas s z).cw, ∀ x, Continuous fun g ↦ X.act (F.chart g) x
  derived : ∀ X ∈ (M.atlas s z).cw, ∃ d : F.R →ₐ[ℂ] Module.End ℂ X.V,
    Compatible F.dirs ((operators X).comp F.chart.toMonoidHom) d
  lines : ∀ χ : UnitaryCharacter F.base.G,
    GLUnitary.line (χ.val.comp F.chart.symm.toMonoidHom) ∈ (M.atlas s z).cw
  twists : ∀ χ : UnitaryCharacter F.base.G, (∀ g, χ.val g * χ.val g = 1) →
    (M.atlas s z).Closed (χ.val.comp F.chart.symm.toMonoidHom)

end RealForm

namespace Catalog
variable {D : LocalData} [LocalAssumptions D] {M : Models}
  (b : Catalog D M) (r : M.Registered D) (k : Parameter)

/-- Each group is represented once for the whole induction. -/
def Categories : Prop := ∀ s z h, (b s z h).Smoothness

variable {b} (a : b.Categories)
include a

theorem regular (c : ILS.MarkedCycle) (Y : Action (M.G k.s k.z))
    (hy : Y ∈ (M.atlas k.s k.z).cw) :
    ∃ X : Smooth (b.marked k c), @CompleteSpace X.E (IsTopologicalAddGroup.rightUniformSpace _) ∧
      ∃ i : Presentation X Y, i.group = (b.shownAt r k c).group := by
  have e := a k.s k.z k.valid
  obtain ⟨j,hj⟩ := e.derived Y hy
  have := e.poly Y hy
  have := e.count Y hy
  let X : Smooth (b.marked k c) :=
    { E := Y.V
      π := (operators Y).comp (b.realForm k).chart.toMonoidHom
      strong := e.strong Y hy
      d := j
      compat := hj }
  exact ⟨X,e.complete Y hy,⟨(b.realForm k).chart,ContinuousLinearEquiv.refl ℂ _,fun _ _ ↦ rfl⟩,
    (b.sameGroup r k c).symm⟩

theorem category : SmoothCategory (M.representatives r.stable) (b.charts r) where
  presentation := by
    intro S s z u
    apply b.every r _ u
    exact fun k c ↦ regular r k a c
  lines := by
    intro S s z u
    apply b.every r _ u
    intro k c χ
    rw [b.sameGroup]
    exact (a k.s k.z k.valid).lines χ

end Catalog

end BMSZ.Theory.GoodParameter
