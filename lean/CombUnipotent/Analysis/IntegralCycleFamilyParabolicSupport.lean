import CombUnipotent.Analysis.IntegralCycleFamilyParabolicGraded
import CombUnipotent.Analysis.IntegralCycleFamilyParabolicLocus
import CombUnipotent.Analysis.IntegralCycleFamilyRecognitionComparison

/-! # Both graded support bounds in Proposition 9.5 -/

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

namespace Weak

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {π : A.G →* (X →L[ℂ] X)} {ρ : U.G →* (Y →L[ℂ] Y)}
  {L : Layers A.V X} {M : Layers U.V Y}

def matrices (L : Layers A.V X) : Set (Module.End ℂ A.V) :=
  {x | Moment.point x ∈ Module.support (Poly A.V) L.Gr}

theorem bounded_source (d : A.CoverData) {v : MarkedCycle}
    (ha : (assignment d xs).has π v)
    (f : Layers.Good (A.native.paths d.finite) A.native.K.subtype π L) :
    ∀ y ∈ matrices (A := A) L, Below y xs := by
  have := ha.2.1.dual
  obtain ⟨L',g,n,hn,_⟩ := ranks d ha
  intro y hy
  change Moment.point y ∈ Module.support (Poly A.V) L.Gr at hy
  rw [support_eq f g] at hy
  apply below_of_zero (D := (A.space.p : Set (Module.End ℂ A.V)))
  intro p hp
  apply RingHom.mem_ker.mp
  exact (Moment.point y).isPrime.mem_of_pow_mem n
    (Module.annihilator_le_of_mem_support hy
      ((Cycle.power_iff.mp hn) (Ideal.pow_mem_pow hp n)))

/-- The support inclusion for scalar parabolic induction. The source
and target actions enter through their two actual filtrations. The
statement has no designated nilpotent orbit or rank cutoff. -/
def parabolic_support (r : ℕ) (L : Layers A.V X) (M : Layers U.V Y) : Prop :=
  matrices (A := U) M ⊆ @closure _ (Zariski.topology (Module.End ℂ U.V))
    (scalar_locus U.space r (matrices (A := A) L))

variable {F : ClassicalGroup.Family A U R s xs q} {k : Cases s xs}
  (u : F.Coordinates k) (h : Setup s xs q)

include h in
theorem dimensions :
    finrank ℂ U.V = (DualPart.momentDescent xs (q.1+q.2)).sum +
      2 * finrank ℂ u.split.flag := by
  rw [U.rank,u.size,u.split.rank,h.good.descent_size]
  exact congrArg (fun a : Signs ↦ a.1 + a.2 + 2 * kappa s xs.sum (q.1+q.2)) F.source

include h in
theorem induced_support (d : A.CoverData) (d' : U.CoverData) {v : MarkedCycle}
    (ha : (assignment d (DualPart.momentDescent xs (q.1+q.2))).has π v)
    (f : Layers.Good (A.native.paths d.finite) A.native.K.subtype π L)
    (g : Layers.Good (U.native.paths d'.finite) U.native.K.subtype ρ M)
    (hi : parabolic_support (A := A) (U := U) (finrank ℂ u.split.flag) L M) :
    Module.support (Poly U.V) M.Gr ⊆
      PrimeSpectrum.zeroLocus (output U.space (doubledOrbit s xs (q.1+q.2)) : Set (Poly U.V)) := by
  have he : U.space.ε = if Orbit.orthogonal s.dual then 1 else -1 := by
    rw [(kind U).2,(F.d k).tgt,F.kind]
  apply rank_support (d := d') g
  intro x hx
  have hm := below_scalar he (ranges u h).1 (h.good.descent h.part).parity
    (dimensions u h) (bounded_source d ha f) (hi hx)
  rw [u.split.rank] at hm
  exact hm

end Weak

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
