import CombUnipotent.Theory.GoodIntegralResidualTwice
import CombUnipotent.Analysis.IntegralCycleFamilyDiagram

/-! # Comparison of the two added columns with the doubled rank bounds -/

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

theorem compare (h : Setup s xs q) (hc : s = .Cstar) (k : Cases s xs)
    (i : I) (T : Module.End ℂ U.V)
    (hb : Below T ((U.sig.dim - (Z.H i).sig.dim) :: ((Z.H i).sig.dim - A.sig.dim) ::
      DualPart.momentDescent xs (q.1+q.2))) : Below T (doubledOrbit s xs (q.1+q.2)) := by
  have he := h.good.naive (.inr (by rw [hc]; rfl))
  have he' := (h.good.doubled_good h.part).naive (.inr (by rw [hc]; rfl))
  have ha : A.sig.dim = q.1+q.2 :=
    congrArg (fun a : Signs ↦ a.1+a.2) F.source
  have hr := Lower.room Z h hc k i
  have hw := Z.size i
  rintro (_|n)
  · rw [Orbit.rank_zero,List.drop_zero,doubled_dimension h F.final]
  have hp := padded xs n
  rw [← h.good.doubled_descent h.part,DualPart.momentDescent,Nat.sub_eq_zero_of_le he'.le,
    DualPart.addFirst_zero] at hp
  rw [show n+1 = 1+n by omega,← List.drop_drop,List.drop_one,← hp,Nat.add_comm 1 n]
  apply (hb (n+1)).trans
  rw [List.drop_succ_cons,DualPart.momentDescent,Nat.sub_eq_zero_of_le he.le,
    DualPart.addFirst_zero]
  cases n with
  | zero =>
    rw [List.drop_zero,List.sum_cons,List.drop_zero]
    omega
  | succ n =>
    rw [List.drop_succ_cons,show n+1 = 1+n by omega,← List.drop_drop,List.drop_one]

theorem lower (h : Setup s xs q) (hc : s = .Cstar) (k : Cases s xs)
    (hv : (assignment a (DualPart.momentDescent xs (q.1+q.2))).has π v)
    (i : I)
    (u : U.CoverData) :
    Controlled u (doubledOrbit s xs (q.1+q.2)) (Z.lifts π i) := by
  have hy : (DualPart.momentDescent xs (q.1+q.2)).sum = A.sig.dim :=
    (h.good.descent_size).trans (congrArg (fun a : Signs ↦ a.1+a.2) F.source).symm
  obtain ⟨M,g,n,hn⟩ := twice_power Z h hc k hy hv i
  refine ⟨M,g,fun T hT ↦ compare Z h hc k i T ?_⟩
  apply below_of_zero (D := (U.space.p : Set (Module.End ℂ U.V)))
  intro p hp
  apply RingHom.mem_ker.mp
  exact (Moment.point T).isPrime.mem_of_pow_mem n
    (Module.annihilator_le_of_mem_support hT
      ((Cycle.power_iff.mp hn) (Ideal.pow_mem_pow hp n)))

end BMSZ.Theory.GoodIntegral.Residual
