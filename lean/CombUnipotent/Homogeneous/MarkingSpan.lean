import CombUnipotent.Homogeneous.MarkingRanks

/-! # Equality of arbitrary complex linear combinations of admissible orbit classes -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}

open ClassicalSpace.PolarOrbit.Infinitesimal Graded
variable {O : OrbitRanks V xs} {i : O.points}
  {b : Analysis.Kind}

variable [FiniteDimensional ℂ V] (hs : AC.ClassicalCover s) (hb : Realizes C b)

open BMSZ.Orbit.MYD _root_.ILS
open scoped TensorProduct

variable {η : G →* ℂ} (J : Indexed s O) (hc : Correction s η)

/-- Add the bundle classes in the ambient group with their complex coefficients. -/
def assemble (s : Cover G C) (O : OrbitRanks V xs) :
    (admissiblePoints s O →₀ ℂ) →ₗ[ℂ] Classes (familyBundles s O) :=
  Finsupp.linearCombination ℂ Subtype.val

/-- The same sum on the free module of all marked diagrams. -/
def labelSum : (admissiblePoints s O →₀ ℂ) →ₗ[ℂ] (MarkedPoint →₀ ℂ) :=
  Finsupp.lmapDomain ℂ ℂ (label hs hb J hc)

theorem labelSum_single (z : admissiblePoints s O) (a : ℂ) :
    labelSum hs hb J hc (Finsupp.single z a) = Finsupp.single (label hs hb J hc z) a :=
  Finsupp.mapDomain_single

omit [FiniteDimensional ℂ V] in
theorem assemble_single (z : admissiblePoints s O) (a : ℂ) :
    assemble s O (Finsupp.single z a) = a • z.val :=
  Finsupp.linearCombination_single _ _ _

include hs hb J in
theorem assemble_injective : Function.Injective (assemble s O) := by
  let e := datumEquiv hs J.slice hb
  have he : (Subtype.val : admissiblePoints s O → Classes (familyBundles s O)) =
      linePoint hs ∘ e.symm := by
    funext z
    exact (congrArg Subtype.val (e.apply_symm_apply z)).symm
  change LinearIndependent ℂ (Subtype.val : admissiblePoints s O → Classes (familyBundles s O))
  rw [he]
  exact (linePoint_independent hs).comp _ e.symm.injective

theorem labelSum_injective : Function.Injective (labelSum hs hb J hc) :=
  Finsupp.mapDomain_injective (label_injective hs hb J hc)

theorem assemble_eq_iff (u v : admissiblePoints s O →₀ ℂ) :
    assemble s O u = assemble s O v ↔ labelSum hs hb J hc u = labelSum hs hb J hc v :=
  (assemble_injective hs hb J).eq_iff.trans (labelSum_injective hs hb J hc).eq_iff.symm

theorem complex_assemble_eq_iff (u v : admissiblePoints s O →₀ ℂ) :
    fibreComplex (classical_family O hs) (assemble s O u) =
      fibreComplex (classical_family O hs) (assemble s O v) ↔
        labelSum hs hb J hc u = labelSum hs hb J hc v :=
  (fibreComplex (classical_family O hs)).injective.eq_iff.trans
    (assemble_eq_iff hs hb J hc u v)

end BMSZ.Homogeneous
