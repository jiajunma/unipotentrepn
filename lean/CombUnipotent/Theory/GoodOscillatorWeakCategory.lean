import CombUnipotent.Theory.GoodOscillatorSections

/-! # The same Lie action on the ordinary smooth category from weak scalar tests -/

noncomputable section

namespace BMSZ.Theory.GoodOscillator
open Analysis Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open Filter Topology
open scoped Classical InnerProductSpace

open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open scoped ContDiff
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodDifferential
open Analysis.OpenCell Analysis.OpenCell.Compact InducedUnitary

theorem of_weak {S : ClassicalGroup} {E : Type} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [PolynormableSpace ℂ E]
    [FirstCountableTopology E] [T2Space E] (π : S.G →* (E →L[ℂ] E))
    (h : @CompleteSpace E (IsTopologicalAddGroup.rightUniformSpace _))
    (hs : ∀ u, Continuous (fun g ↦ π g u))
    (hw : ∀ d : ℝ → S.G, Direction d → ∀ u (L : E →L[ℂ] ℂ),
      ContDiff ℝ 2 (fun t ↦ L (π (d t) u))) : WeakAction π := by
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  refine ⟨hs,fun d hd ↦ ?_⟩
  have hh : Closure.Weak (π ∘ d) := hw d hd
  obtain ⟨Z,hZ⟩ := hh.derivative
  refine ⟨Z,fun u L ↦ ?_⟩
  have he := direction_derivative hd hh hZ u L 0
  rw [hd.zero,map_one] at he
  exact he

variable {D : LocalData} {M : Models} {s : Kind} {z : Signs} {f : RealForm D M s z}

/-- Ordinary CW data with scalar second derivatives in real directions. -/
structure WeakCategory (f : RealForm D M s z) : Prop where
  poly : ∀ X ∈ (M.atlas s z).cw, PolynormableSpace ℂ X.V
  count : ∀ X ∈ (M.atlas s z).cw, FirstCountableTopology X.V
  complete : ∀ X ∈ (M.atlas s z).cw, @CompleteSpace X.V (IsTopologicalAddGroup.rightUniformSpace _)
  strong : ∀ X ∈ (M.atlas s z).cw, ∀ x, Continuous fun g ↦ X.act (f.chart g) x
  smooth : ∀ X ∈ (M.atlas s z).cw, ∀ d : ℝ → f.base.G, Direction d →
    ∀ u (L : X.V →L[ℂ] ℂ), ContDiff ℝ 2 (fun t ↦ L (X.act (f.chart (d t)) u))
  lines : ∀ χ : UnitaryCharacter f.base.G,
    GLUnitary.line (χ.val.comp f.chart.symm.toMonoidHom) ∈ (M.atlas s z).cw
  twists : ∀ χ : UnitaryCharacter f.base.G, (∀ g, χ.val g * χ.val g = 1) →
    (M.atlas s z).Closed (χ.val.comp f.chart.symm.toMonoidHom)

namespace WeakCategory
variable (a : WeakCategory f) (X : Action (M.G s z)) (hX : X ∈ (M.atlas s z).cw)

include a hX in
theorem weak : WeakAction (S := f.base) ((operators X).comp f.chart.toMonoidHom) := by
  have := a.poly X hX
  have := a.count X hX
  exact of_weak _ (a.complete X hX) (a.strong X hX) (a.smooth X hX)

theorem category (u : AtGroup f) (a : WeakCategory f) : f.Smoothness where
  poly := a.poly
  count := a.count
  complete := a.complete
  strong := a.strong
  lines := a.lines
  twists := a.twists
  derived Y hY := by
    have := a.poly Y hY
    have : SeparatingDual ℂ Y.V := Moment.separating
    exact ⟨_,u.realization.compatible (a.weak Y hY) f.add⟩

end WeakCategory


structure Conditions (b : Catalog D M) : Prop where
  smooth : ∀ s z h, WeakCategory (b s z h)
  pairs : Catalog.Pairs M
  nonzero : GoodSingleton.Nonzero M
  constants : b.Constants

theorem Conditions.groups {b : Catalog D M} (r : Conditions b) (u : LieModels b) : Groups b :=
  ⟨fun s z h ↦ (r.smooth s z h).category (u s z h),r.pairs,r.nonzero,r.constants⟩

end BMSZ.Theory.GoodOscillator
