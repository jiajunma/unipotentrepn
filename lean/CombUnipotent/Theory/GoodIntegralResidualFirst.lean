import CombUnipotent.Theory.GoodIntegralResidualColumn

/-! # The first lower full lift obeys every power-rank inequality -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Residual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

open SquareRoot FullBound

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : ClassicalGroup.Family A U R s xs q} {I : Type} (Z : F.Residue I)

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [PolynormableSpace ℂ E] [FirstCountableTopology E]
  {π : A.G →* (E →L[ℂ] E)} {a : A.CoverData} {ys : DualPart} {v : MarkedCycle}

set_option maxHeartbeats 900000 in
/-- The first lower lift starts at the preceding filtration. -/
theorem first_power (h : Setup s xs q) (hc : s = .Cstar) (i : Cases s xs)
    (hy : ys.sum = A.sig.dim) (ha : (assignment a ys).has π v)
    (j : I) :
    ∃ M, Layers.Good ((Z.H j).native.paths (Z.phase j).middle.finite)
      (Z.H j).native.K.subtype (⇑(Symplectic.full (Z.d j).first π)) M ∧
      ∃ n, power M.Gr (output (Z.H j).space (((Z.H j).sig.dim - A.sig.dim) :: ys)) n = ⊥ := by
  obtain ⟨_,hu,L,g,hg,_⟩ := ha
  have hv : Cycle.Valid (shared A) (compact a.standard.line) ys g.compact := hg
  obtain ⟨_,⟨m,hp⟩,u,he,d,hd⟩ := Cycle.valid_iff.mp hv
  have hr : (shared A).rep = (src (Z.H j) A).rep := rfl
  have hx : Cycle.Extends (src (Z.H j) A) (compact a.standard.line) g.compact :=
    ⟨u,he,change_compatible hr d,
      change_algebraic hr (shared_correction A) (law (Z.d j).src).left.2 hd _⟩
  exact column (Z.phase j).middle a (Z.d j).D
    ((Z.phase j).first.normalized (Z.phase j).middle.standard a.standard
      (.inl (Z.d j).src)) (Lower.room Z h hc i j) hu g hx hy hp

end BMSZ.Theory.GoodIntegral.Residual
