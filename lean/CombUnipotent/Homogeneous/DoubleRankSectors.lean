import CombUnipotent.Homogeneous.DoubleRankDeterminant
import CombUnipotent.Homogeneous.DoubleRankExtension
import CombUnipotent.Homogeneous.KernelSign

/-! # Central sectors and the determinant on the complex bundle group -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct
open Stabilizer SYD AC.Bundles

variable {V W U G H K : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  [Group G] [Group H] [Group K]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {R : ClassicalSpace U}
  {s : Cover G C} {t : Cover H P} {r : Cover K R}
  {xs ys zs : DualPart} {b : Analysis.Kind}

variable [FiniteDimensional ℂ V]

/-- Matching central sector of (4.9), spanned by the actual
stabilizer representations with the required sheet action. -/
def matchingSector (hs : AC.ClassicalCover s) (ys : DualPart) :
    Submodule ℂ (GroupOf s ys) :=
  Submodule.span ℂ {x | ∃ A : AC.Generator s ys,
    GenuineFibre s (orbitRanks C ys) A.base A.action ∧
      AC.Bundles.extend hs ys (entryClass A) = x}

/-- A kernel element acts by the wrong scalar after normalization. -/
def oppositeFibre (A : AC.Generator s ys) : Prop :=
  ∃ g : groupAt s (orbitRanks C ys) A.base, s.rep g.val = 1 ∧
    ∀ x, s.vacuum g.val • A.action g x = -x

def oppositeSector (hs : AC.ClassicalCover s) (ys : DualPart) :
    Submodule ℂ (GroupOf s ys) :=
  Submodule.span ℂ {x | ∃ A : AC.Generator s ys, oppositeFibre A ∧
    AC.Bundles.extend hs ys (entryClass A) = x}

def determinantClass (hs : AC.ClassicalCover s) (ys : DualPart) :
    GroupOf s ys →ₗ[ℂ] GroupOf s ys :=
  let e := classicalOrder hs ys
  let a := e.symm.toAddEquiv.toAddMonoidHom.comp
    ((determinantAssignment s ys).onK.toAddMonoidHom.comp e.toAddEquiv.toAddMonoidHom)
  a.toIntLinearMap.baseChange ℂ

theorem determinantClass_extend (hs : AC.ClassicalCover s) (x : AC.KGroup s ys) :
    determinantClass hs ys (AC.Bundles.extend hs ys x) =
      AC.Bundles.extend hs ys ((determinantAssignment s ys).onK x) := by
  rw [determinantClass,extend_pure,extend_pure,LinearMap.baseChange_tmul]
  change _ ⊗ₜ[ℤ] ((classicalOrder hs ys).symm ((determinantAssignment s ys).onK
    (classicalOrder hs ys ((classicalOrder hs ys).symm x)))) = _
  rw [(classicalOrder hs ys).apply_symm_apply]

theorem determinantClass_entry (hs : AC.ClassicalCover s) (A : AC.Generator s ys) :
    determinantClass hs ys (AC.Bundles.extend hs ys (entryClass A)) =
      AC.Bundles.extend hs ys (entryClass (determinantEntry A)) := by
  rw [determinantClass_extend]
  exact congrArg (AC.Bundles.extend hs ys) ((determinantAssignment s ys).on_bundle A)

theorem determinantClass_rank (hs : AC.ClassicalCover s) (i : (orbitRanks C ys).points)
    (x : GroupOf s ys) : orbitRank s i (determinantClass hs ys x) = orbitRank s i x := by
  suffices h : (orbitRank s i).comp (determinantClass hs ys) = orbitRank s i from
    LinearMap.congr_fun h x
  refine extend_test hs (fun y ↦ ?_)
  rw [LinearMap.comp_apply,determinantClass_extend,orbitRank_extend,orbitRank_extend]
  have eq := LinearMap.congr_fun (determinantAssignment s ys).weak y
  rw [LinearMap.comp_apply] at eq
  rw [eq]

end BMSZ.Homogeneous
