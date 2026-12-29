import CombUnipotent.Howe.ProjectionFirstCycle
import CombUnipotent.AC.CartanEstimate
import CombUnipotent.AC.Boundary

/-!
# Detection by a dimension bound on the actual graded support

The assigned marked diagram supplies a point of the full complex
stratum, including in even orthogonal type. Any nonzero object with
zero top cycle has strictly smaller support than half this stratum.
The support is measured in the trace coordinates of the matrix Lie
algebra and is computed from an arbitrary good filtration.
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

abbrev stratum := shape (groupAt p.kind p.sign).space (SquareRoot.orbit p)

theorem stratum_nonempty : (stratum p).Nonempty := by
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr (Homogeneous.paint_ne p)
  have h := predicted_points p (forgetPoint i) (by
    rw [weak_point (Homogeneous.paint_multiplicity p) hi]; exact zero_lt_one)
  obtain ⟨hp,hc,_⟩ := Cycle.representative_spec (Cycle.orbitRanks_mem.mp h)
  exact ⟨_,hp.1,hc⟩

def traceDimension (U : Set (Module.End ℂ (groupAt p.kind p.sign).V)) : ℕ :=
  AV.DualSpace.dim (tracePoint (groupAt p.kind p.sign).space '' U)

variable {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {t : (groupAt p.kind p.sign).G →* (X →L[ℂ] X)} {v : MarkedCycle}
  (F : Layers (groupAt p.kind p.sign).V X)

abbrev gradedSet := Weak.matrices (A := groupAt p.kind p.sign) F

theorem support_closure (h : (paintCycles p).has t v)
    (g : Layers.Good (paintedPaths p) (groupAt p.kind p.sign).native.K.subtype t F) :
    gradedSet p F ⊆ shapeClosure (groupAt p.kind p.sign).space (SquareRoot.orbit p) := by
  intro x hx
  exact closure_order _ _ (stratum_nonempty p)
    ⟨(Weak.supported_in_p (d := atCover p) g hx).1,Weak.bounded_source (atCover p) h.1 g x hx⟩

theorem dimension_point [Nontrivial X] (h : (paintCycles p).has t v)
    (g : Layers.Good (paintedPaths p) (groupAt p.kind p.sign).native.K.subtype t F)
    (lo : traceDimension p (stratum p) ≤ 2 * traceDimension p (gradedSet p F)) :
    ∃ x ∈ gradedSet p F, x ∈ (groupAt p.kind p.sign).space.p ∧
      HasColumns x (SquareRoot.orbit p) := by
  have hp : gradedSet p F ⊆ (groupAt p.kind p.sign).space.p :=
    fun _ hx ↦ Weak.supported_in_p (d := atCover p) g hx
  have hn : (gradedSet p F).Nonempty := ⟨0,graded_origin p h F g⟩
  have hit : ¬ Disjoint (gradedSet p F) (stratum p) := fun he ↦
    (AC.Boundary.strict_boundary _ _ (stratum_nonempty p) _ hn hp
      (support_closure p F h g) he).not_ge lo
  obtain ⟨x,hx,hy⟩ := Set.not_disjoint_iff.mp hit
  exact ⟨x,hx,hp hx,hy.2⟩

theorem dimension_visible [Nontrivial X] (h : (paintCycles p).has t v)
    (g : Layers.Good (paintedPaths p) (groupAt p.kind p.sign).native.K.subtype t F)
    (lo : traceDimension p (stratum p) ≤ 2 * traceDimension p (gradedSet p F)) :
    v ≠ 0 := by
  have := h.1.2.1.dual
  obtain ⟨x,hx,hp,hc⟩ := dimension_point p F h g lo
  have ha (L : Layers (groupAt p.kind p.sign).V X)
      (f : Layers.Good (paintedPaths p) (groupAt p.kind p.sign).native.K.subtype t L) :
      x ∈ gradedSet p L := Weak.support_le g f hx
  obtain ⟨i,_,hi⟩ := MixedBound.marked_nonzero (atCover p) h.1
    (fun L f ↦ ⟨x,ha L f,hp,hc⟩)
  rintro rfl
  simp at hi

theorem null_dimension [Nontrivial X] (h : (paintCycles p).has t 0)
    (g : Layers.Good (paintedPaths p) (groupAt p.kind p.sign).native.K.subtype t F) :
    2 * traceDimension p (gradedSet p F) < traceDimension p (stratum p) :=
  lt_of_not_ge fun hi ↦ dimension_visible p F h g hi rfl

end BMSZ.Theory.Paper.Howe
