import CombUnipotent.Howe.ProjectionLayer

/-!
# Comparing PBW dimension with the actual smooth support

Use precisely the algebraic module identified with the compact-finite
vectors. The images of its good filtration give a good filtration of the
smooth module. This comparison works before any assumption on the
infinitesimal character and makes no simplicity assumption.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.Positive Analysis.Symplectic Analysis.StarExact _root_.ILS
open scoped Classical
open Theory.GoodTower Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.RootDensity Analysis.Heisenberg MeasureTheory
open Analysis.Positive.ClassicalRoots Construction RowCharacters
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Heisenberg.TensorIdentification Orbit

open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer
open Analysis.OpenCell.Compact Analysis.Polar.Lie
open scoped ComplexConjugate

open Orbit.MYD _root_.ACResult FamilyBounds Orbit.Levi
open BMSZ.AC Counting.Continuation BMSZ.Theory.Annihilator
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {ys : DualPart} (p : Paint ys)
open ClassicalSpace ClassicalSpace.PolarOrbit
variable {E X : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup X] [Module ℂ X]
  {t : (groupAt p.kind p.sign).G →* (E →L[ℂ] E)} {v : MarkedCycle}
  {s : Cover (ClassicalLift.Points (groupAt p.kind p.sign)) (groupAt p.kind p.sign).space}
  {M : HC s X} {j : X →ₗ[ℂ] E}
  (r : RealizesFinite (atCover p) t M j)

include r

theorem compare_support (F : Layers (groupAt p.kind p.sign).V X)
    (g : AC.Good F M.K) (a : ∀ u, F.act u = M.D (HC.direction (groupAt p.kind p.sign).space u)) :
    ∃ L : Layers (groupAt p.kind p.sign).V E,
      Layers.Good (paintedPaths p) (groupAt p.kind p.sign).native.K.subtype t L ∧
      Symbols.support (groupAt p.kind p.sign).space F.Gr = gradedSet p L := by
  obtain ⟨D,hd⟩ := r.derivative
  have e : ∀ u x, j (F.act u x) = D.act u (j x) := by
    intro u x
    rw [a,hd]
  have G := image_good r F g D e
  have := g.fg
  refine ⟨_,G,Set.ext fun x ↦ ?_⟩
  change _ ↔ Moment.point x ∈ Module.support _ (F.image j D.act e).Gr
  have hp : Moment.point x ∈ Module.support _ (F.image j D.act e).Gr →
      x ∈ (groupAt p.kind p.sign).space.p := Weak.supported_in_p (d := atCover p) G
  rw [← (graded_image F j D.act e r.injective).support_eq] at hp ⊢
  refine ⟨fun h ↦ Module.mem_support_iff_of_finite.mpr (fun _ hv ↦ h.2 _ hv),
    fun h ↦ ⟨hp h,?_⟩⟩
  exact fun _ hq ↦ Module.mem_support_iff_of_finite.mp h hq

theorem compact_dimension (l : M.FiniteLength) :
    ∃ L : Layers (groupAt p.kind p.sign).V E,
      Layers.Good (paintedPaths p) (groupAt p.kind p.sign).native.K.subtype t L ∧
      AV.DualSpace.dim ((AV.enveloping (matrixLie (groupAt p.kind p.sign).space)).av M.fibre)
        ≤ 2 * traceDimension p (gradedSet p L) := by
  obtain ⟨F,g,a⟩ := M.exists_good l
  obtain ⟨L,h,he⟩ := compare_support p r F g a
  refine ⟨L,h,?_⟩
  rw [← he]
  exact AC.Growth.symbol_growth s X M F g a

theorem compact_visible [Nontrivial E] (l : M.FiniteLength) (h : (paintCycles p).has t v)
    (lo : traceDimension p (stratum p) ≤
      AV.DualSpace.dim ((AV.enveloping (matrixLie (groupAt p.kind p.sign).space)).av M.fibre)) :
    v ≠ 0 := by
  obtain ⟨L,g,hi⟩ := compact_dimension p r l
  exact dimension_visible p L h g (lo.trans hi)

end BMSZ.Theory.Paper.Howe
