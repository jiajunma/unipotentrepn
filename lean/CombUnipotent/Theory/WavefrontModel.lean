import CombUnipotent.Theory.WavefrontPoint
import CombUnipotent.Theory.ParabolicActions

/-! # Register the two good filtrations at their common inducing flag -/

noncomputable section
namespace BMSZ.Theory
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.InductionStep BMSZ.Moment.Signed OrbitFibre OrbitFibre.Polarized
open scoped Classical

namespace WavefrontRow

variable {A U R : InductionStep.ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {i k : Cases s xs} (Z : Weak.Diagrams A U R s xs q i) (u : Z.family.Coordinates k)
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]

/-- Actual filtrations and real cycles only. Both comparisons are obtained
later by applying the registered classical inputs to this one pair. -/
structure Pair (π : A.G →* (X →L[ℂ] X)) (ρ : U.G →* (Y →L[ℂ] Y)) where
  source : real_source u
  target : real_target u
  L : Layers A.V X
  M : Layers U.V Y
  left : Layers.Good (A.native.paths (Z.phase k).source.finite) A.native.K.subtype π L
  right : Layers.Good (U.native.paths (Z.phase i).target.finite) U.native.K.subtype ρ M

variable {π : A.G →* (X →L[ℂ] X)} {ρ : U.G →* (Y →L[ℂ] Y)}
  (p : Pair Z u π ρ)

/-- The model at a single Levi extension of the given source representation.
The two class values, both bounded loci and the flag are computed, leaving
only the registration of this actual pair and its real wavefront cycles. -/
def model : ParabolicModel := by
  haveI := Polarized.graded_noetherian p.left
  haveI := Polarized.graded_noetherian p.right
  have ht := row_type (F := Z.family) (k := k)
  exact {
    V := U.V
    C := U.space
    s := s.dual
    hs := ht
    P := u.split.flag
    hp := flag u
    xs := DualPart.momentDescent xs (q.1+q.2)
    source := point _ ((flag u).adapted.row ht) (source_labels u) p.L.Gr p.source
    target := point _ ht (target_labels u) p.M.Gr p.target
    Levi := Unit
    restriction _ := ()
    normalized _ := () }

theorem source_bounded {v : ILS.MarkedCycle}
    (ha : (assignment (Z.phase k).source (DualPart.momentDescent xs (q.1+q.2))).has π v) :
    (model Z u p).restriction () ∈ (model Z u p).source.bounded :=
  Weak.rank_support (d := (Z.phase k).source) p.left (Weak.bounded_source _ ha p.left)

theorem source_coefficients (h : (model Z u p).SchmidVilonen)
    (hs : (model Z u p).restriction () ∈ (model Z u p).source.bounded) :
    ∀ j ∈ (orbitRanks A.space (DualPart.momentDescent xs (q.1+q.2))).points,
      RealClasses.encode p.source j = Weak.multiplicity
        (orbitRanks A.space (DualPart.momentDescent xs (q.1+q.2))) p.L.Gr j := by
  have := Polarized.graded_noetherian p.left
  exact open_coefficients _ ((flag u).adapted.row (row_type (F := Z.family) (k := k)))
    (source_labels u) p.L.Gr p.source hs h.1

theorem target_coefficients (h : (model Z u p).SchmidVilonen)
    (ht : (model Z u p).normalized () ∈ (model Z u p).target.bounded) :
    ∀ j ∈ (orbitRanks U.space (doubledOrbit s xs (q.1+q.2))).points,
      RealClasses.encode p.target j = Weak.multiplicity
        (orbitRanks U.space (doubledOrbit s xs (q.1+q.2))) p.M.Gr j := by
  have := Polarized.graded_noetherian p.right
  exact open_coefficients _ (row_type (F := Z.family) (k := k))
    (target_labels u) p.M.Gr p.target ht h.2

end WavefrontRow
end BMSZ.Theory
