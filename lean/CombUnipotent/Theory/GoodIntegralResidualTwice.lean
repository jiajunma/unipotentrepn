import CombUnipotent.Theory.GoodIntegralResidualFirst

/-! # The second lower full lift retains the source rank bounds -/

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

open SquareRoot FullBound Fock.Analytic

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : ClassicalGroup.Family A U R s xs q} {I : Type} (Z : F.Residue I)

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [PolynormableSpace ℂ E] [FirstCountableTopology E]
  {π : A.G →* (E →L[ℂ] E)} {a : A.CoverData} {ys : DualPart} {v : MarkedCycle}

set_option maxHeartbeats 1400000 in
theorem twice_power (h : Setup s xs q) (hC : s = .Cstar) (k : Cases s xs)
    (hy : ys.sum = A.sig.dim) (hv : (assignment a ys).has π v)
    (i : I) :
    ∃ M, Layers.Good (U.native.paths (Z.phase i).target.finite)
      U.native.K.subtype (Z.lifts π i) M ∧
      ∃ n, power M.Gr (output U.space
        ((U.sig.dim - (Z.H i).sig.dim) :: ((Z.H i).sig.dim - A.sig.dim) :: ys)) n = ⊥ := by
  have hd : (Z.H i).sig.kind = U.sig.kind.dual := by
    rw [(Z.d i).tgt,dual_dual]
  have hs := F.final
  rw [hC] at hs
  have ha := Lower.admits (S := Z.H i) (Z.d i).first π
  obtain ⟨L,g,m,hp⟩ := first_power Z h hC k hy hv i
  have he : (((Z.H i).sig.dim - A.sig.dim) :: ys).sum = (Z.H i).sig.dim := by
    simp [hy,Nat.sub_add_cancel (Lower.room Z h hC k i)]
  exact column (Z.phase i).target (Z.phase i).middle (Z.d i).D'
    ((Z.phase i).second.normalized (Z.phase i).target.standard
      (Z.phase i).middle.standard (.inl hd)) (Lower.size hs (Z.size i)) ha g
    (Lower.extension (Z.phase i).middle U (Z.kind i) ha g (Lower.covariance Z π i)) he hp

end BMSZ.Theory.GoodIntegral.Residual
