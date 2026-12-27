import CombUnipotent.Analysis.IntegralCycleFamilyLowerHowe

/-! # The first lower full lift from the preceding row -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

namespace Lower

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : ClassicalGroup.Family A U R s xs q} {I : Type} (Z : F.Residue I)

/-- Positivity and quaternionic parity give the two spare dimensions
needed to realize the first lower lift by the same Fock argument. -/
theorem room (h : Setup s xs q) (hc : s = .Cstar) (i : Cases s xs) (j : I) :
    A.sig.dim ≤ (Z.H j).sig.dim := by
  have hk := h.good.kappa_pos h.part.sorted h.size
  have he := (F.split h (Submodule.zero_mem _) i).kappa_even (.inl ((F.kind i).trans hc))
  have ha : A.sig.dim = q.1+q.2 :=
    congrArg (fun a : Signs ↦ a.1+a.2) F.source
  have hd := Z.size j
  rw [hc] at hk he
  simp only [kappa,quaternionic,ite_true] at hk he
  omega

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [PolynormableSpace ℂ E] [FirstCountableTopology E]
  {π : A.G →* (E →L[ℂ] E)} {a : A.CoverData} {ys : DualPart} {v : MarkedCycle}

set_option maxHeartbeats 900000 in
/-- The preceding row already supplies a good filtration and compact
extension on the source. They suffice for every first lower full lift,
including the case in which the two defining dimensions are equal. -/
theorem first (h : Setup s xs q) (hc : s = .Cstar) (i : Cases s xs)
    (ha : (assignment a ys).has π v)
    (hE : @CompleteSpace E (IsTopologicalAddGroup.rightUniformSpace _)) (j : I) :
    Howe Z π j := by
  obtain ⟨_,hu,L,g,hg,_⟩ := ha
  have := hu.separated
  have hm := InductionStep.admissible (dk := A.dk) (i := A.native.K.subtype) (t := π)
    hE hu.strong (g.countableTypes.irreducible hE)
  have hv : Cycle.Valid (shared A) (compact a.standard.line) ys g.compact := hg
  obtain ⟨_,_,u,he,d,hd⟩ := Cycle.valid_iff.mp hv
  have hr : (shared A).rep = (src (Z.H j) A).rep := rfl
  have hx : Cycle.Extends (src (Z.H j) A) (compact a.standard.line) g.compact :=
    ⟨u,he,change_compatible hr d,
      change_algebraic hr (shared_correction A) (law (Z.d j).src).left.2 hd _⟩
  have hf := groups (Z.phase j).middle a (Z.d j).D
    ((Z.phase j).first.normalized (Z.phase j).middle.standard a.standard
      (.inl (Z.d j).src)) (room Z h hc i j) hu g hx hm rfl
  obtain ⟨M,f,_⟩ := hf.grade
  exact ⟨M,f⟩

end Lower

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
