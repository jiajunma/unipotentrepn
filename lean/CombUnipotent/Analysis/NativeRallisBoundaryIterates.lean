import CombUnipotent.Analysis.NativeRallisBoundaryRank

/-! # The strict rank cutoff on smaller full quotients -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Boundary
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds
open Symplectic Symplectic.Two Module Heisenberg MeasureTheory Topology
open BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open QuotientDual BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal StarExact.Decay BMSZ.Orbit.MYD _root_.ILS
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded PolynomialImage Moment.Cycle Moment.Cycle.Stabilizer
open Moment.Cycle.Stabilizer.SquareRoot
open scoped Classical Fibres

attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient StarExact.full_smul StarExact.full_t2

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : ClassicalGroup.Family A U R s xs q} {I : Type} (Z : F.Residue I)
  (h : Setup s xs q) (hc : s = .Cstar) (i : Cases s xs)

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [PolynormableSpace ℂ E] [FirstCountableTopology E]
  {π : A.G →* (E →L[ℂ] E)} {d : A.CoverData} {v : MarkedCycle}
  (ha : (assignment d (DualPart.momentDescent xs (q.1+q.2))).has π v)

include h hc i ha

/-- On the given pair of smaller oscillators, express the support
bound of the two full lifts in the coordinates of the doubled row. -/
theorem lower_bound (u : U.CoverData) (j : I) :
    Supported u (outer xs) (Z.lifts π j) := by
  have hy : (DualPart.momentDescent xs (q.1+q.2)).sum = A.sig.dim :=
    h.good.descent_size.trans (congrArg (fun a : Signs ↦ a.1+a.2) F.source).symm
  obtain ⟨_,h₁,h₂⟩ := sizes Z h hc i j
  have t := Theory.GoodIntegral.Residual.twice_power Z h hc i hy ha j
  rw [h₁,h₂,(descent h hc).2.1] at t
  exact t

theorem lower_strict (u : U.CoverData) (j : I) :
    Supported u (doubledOrbit s xs (q.1+q.2)) (Z.lifts π j) ∧
      ∀ w, (Weak.actual u (doubledOrbit s xs (q.1+q.2))).has (Z.lifts π j) w → w = 0 := by
  have m := lower_bound Z h hc i ha u j
  have e := smaller_ranks h hc (sizes Z h hc i j).1
  exact ⟨m.mono e.1,fun _ ↦ m.zero ⟨1,e.2⟩⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Boundary
