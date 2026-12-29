import CombUnipotent.Homogeneous.TwistedSquare
import CombUnipotent.Analysis.IntegralLeviIrreducible

/-! # Classifying any admissible fibre on a classical nilpotent orbit -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}

open ClassicalSpace.PolarOrbit.Infinitesimal Graded
variable {O : OrbitRanks V xs} {i : O.points}
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {ρ : Stabilizer.groupAt s O i →* Module.End ℂ X}

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ X] {b : Analysis.Kind}
  (hs : AC.ClassicalCover s)
  (ha : Stabilizer.Polynomial (Stabilizer.groupAt s O) (Stabilizer.coordinates s) ρ)
  (hr : AdmissibleFibre s O i ρ)

/-- An arbitrary admissible fibre, expressed in the coordinates of the matrix
classification after twisting on the covering group. -/
def matrixSpace : AdmissibleSpace s (O.matrix i) X where
  rep := matrixTwist hs hr.2.1
  algebraic := matrixTwist_regular hs hr.2.1 ha
  square _ hp _ hk := matrixTwist_variation hs hr.2.1 hr.2.2 hp hk

theorem matrixSpace_simple : (matrixSpace hs ha hr).Irreducible :=
  (matrixTwist_simple hs hr.2.1).mp hr.1

include hs ha hr in
theorem admissible_dimension (hb : Realizes C b) (hx : O.matrix i ∈ C.p)
    (hn : IsNilpotent (O.matrix i)) : finrank ℂ X = 1 :=
  ((matrixSpace hs ha hr).irreducible_iff hb hx hn).mp (matrixSpace_simple hs ha hr)

theorem matrixSpace_scalar (e : Cycle.Datum s (O.matrix i)) :
    (∀ g v, (matrixSpace hs ha hr).rep g v = e.twist g • v) ↔
      ∀ g v, ρ g v = e.action g.val • v := by
  have he (g : Stabilizer.groupAt s O i) (v : X) :
      (matrixSpace hs ha hr).rep (matrixProjection s O i g) v =
        e.twist (matrixProjection s O i g) • v ↔ ρ g v = e.action g.val • v := by
    have ht : s.vacuum g.val * e.action g.val = e.twist (matrixProjection s O i g) :=
      unvacuum_at e.twist (Stabilizer.central_at g)
    change matrixTwist hs hr.2.1 (matrixProjection s O i g) v = _ ↔ _
    rw [matrixTwist_apply,LinearMap.smul_apply,← ht,mul_smul]
    exact (smul_right_injective _ (char_nonzero s.vacuum g.val)).eq_iff
  constructor
  · exact fun h g v ↦ (he g v).mp (h _ _)
  intro h a v
  obtain ⟨g,rfl⟩ := matrixProjection_onto s O i a
  exact (he g v).mpr (h g v)

include hs ha hr in
theorem admissible_line (hb : Realizes C b) (hx : O.matrix i ∈ C.p)
    (hn : IsNilpotent (O.matrix i)) :
    ∃! e : Cycle.Datum s (O.matrix i), ∀ g v, ρ g v = e.action g.val • v := by
  obtain ⟨e,he,hu⟩ := (matrixSpace hs ha hr).line hb hx hn (matrixSpace_simple hs ha hr)
  exact ⟨e,(matrixSpace_scalar hs ha hr e).mp he,fun f hf ↦
    hu f ((matrixSpace_scalar hs ha hr f).mpr hf)⟩

end BMSZ.Homogeneous
