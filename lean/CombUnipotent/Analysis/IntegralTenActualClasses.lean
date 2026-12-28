import CombUnipotent.Analysis.IntegralTenActualDoubled
import CombUnipotent.Analysis.IntegralCycleFamilyFixed

/-! # Stabilizer classes read from integral and full cycles -/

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

variable {S : ClassicalGroup} (a : S.CoverData) {xs : DualPart}
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {t : S.G →* (X →L[ℂ] X)} {v : MarkedCycle}

def decoded (S : ClassicalGroup) (xs : DualPart) :=
  decode (index S xs) (kind S) (shared_correction S)

/-- A computed class of genuine stabilizer representations on the specified
orbit. The support of the marking is in the admissible locus. -/
structure Realized (xs : DualPart) (t : S.G →* (X →L[ℂ] X)) (v : MarkedCycle) : Prop where
  computes : fullClass a xs t (decoded S xs v)
  paired : (decoded S xs v,v) ∈ Stabilizer.paired (shared S) (orbitRanks S.space xs)
    S.sig.kind (SquareRoot.root S.space S.sig.kind)
  free : MultiplicityFree v

theorem realized (h : (lines a xs).has t v) : Realized a xs t v := by
  obtain ⟨ha,hv,L,f,hf,hp⟩ := h
  have e := paired_decode (index S xs) (kind S) (shared_correction S) hp
  refine ⟨⟨ha.2.1,L,f,hf,e.symm⟩,?_,hv⟩
  exact (show decoded S xs v = _ from e).symm ▸ hp

variable {a} (h : Realized a xs t v)
include h

theorem Realized.value {u} (g : fullClass a xs t u) : u = decoded S xs v :=
  Layers.Computes.unique g h.computes

theorem Realized.ranks :
    weak (shared S) (orbitRanks S.space xs) (decoded S xs v) = MYD.forget v :=
  paired_weak (index S xs) h.paired

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
