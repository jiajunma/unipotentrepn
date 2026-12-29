import CombUnipotent.Homogeneous.HalfTrace

/-! # Definition 4.2 and its comparison for all equivariant bundles -/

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

def AdmissibleEntry (s : Cover G C) (O : OrbitRanks V xs)
    (A : Stabilizer.Entry (Stabilizer.groupAt s O) (Stabilizer.coordinates s)) : Prop :=
  AdmissibleFibre s O A.base A.action

/-- The infinitesimal action is that of the stabilizer on the fibre at its fixed point. -/
def AdmissibleBundle (E : ClassicalBundle O s) : Prop :=
  E.Simple ∧ GenuineBundle E ∧
  ∀ p ∈ central C (O.matrix E.base), ∀ k, LiftedCurve s (O.matrix E.base) p k →
    ∀ v : E.space, ∀ l : Module.Dual ℂ E.space,
      HasDerivAt (fun z ↦ l (E.action.act (k z) E.basepoint v))
        ((tr (ad p) (central C (O.matrix E.base)) / 2) * l v) 0

variable [FiniteDimensional ℂ V]

theorem admissible_fibre_iff (hs : AC.ClassicalCover s) (E : ClassicalBundle O s) :
    AdmissibleBundle E ↔ AdmissibleEntry s O (E.fibre (classical_family O hs)) := by
  unfold AdmissibleBundle
  rw [Bundle.simple_iff (classical_family O hs),genuine_fibre_iff hs]
  rfl

theorem admissible_associated_iff (hs : AC.ClassicalCover s)
    (A : Stabilizer.Entry (Stabilizer.groupAt s O) (Stabilizer.coordinates s)) :
    AdmissibleBundle (associatedBundle (classical_family O hs) A) ↔ AdmissibleEntry s O A := by
  rw [admissible_fibre_iff hs,associated_fibre]

theorem admissible_pullback_iff (hs : AC.ClassicalCover s) (E : ClassicalBundle O s) :
    AdmissibleBundle E ↔ AdmissibleEntry s O (E.pullback (classical_family O hs)).fibre := by
  rw [Bundle.pullback_fibre,admissible_fibre_iff hs]

omit [FiniteDimensional ℂ V] in
theorem admissible_entry_iff [FiniteDimensional ℂ X]
    (h : Stabilizer.Polynomial (Stabilizer.groupAt s O) (Stabilizer.coordinates s) ρ) :
    AdmissibleEntry s O (Stabilizer.entry h) ↔ AdmissibleFibre s O i ρ := by
  symm
  apply AdmissibleFibre.equiv_iff (Stabilizer.coords X)
  intro g v
  change _ = Stabilizer.coords X (ρ g ((Stabilizer.coords X).symm (Stabilizer.coords X v)))
  rw [LinearEquiv.symm_apply_apply]

end BMSZ.Homogeneous
