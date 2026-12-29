import CombUnipotent.Homogeneous.DoubleRankFirstStatement
import CombUnipotent.Homogeneous.MatrixProjection
import CombUnipotent.AC.Kernel
import CombUnipotent.Analysis.IntegralBundleIncidence

/-! # The joint kernel on an arbitrary stabilizer representation -/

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

open OrbitFibre Characters

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {A : AC.Generator s (DualPart.momentDescent xs (finrank ℂ V))}
  {j : (orbitRanks P xs).points} {f : W →ₗ[ℂ] V}
  {L : AC.KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+ AC.KGroup (dualCover t) xs}

/-- The kernel of the projection of a joint stabilizer acts through
the given stabilizer representation, with its source vacuum. -/
def jointKernelAction (t : Cover H P) (A : AC.Generator s (DualPart.momentDescent xs (finrank ℂ V)))
    (hf : f ∈ AC.incident P C A.base j) : s.stabilizer f →* Module.End ℂ A.space :=
  (vacuumTwist A.action).comp (Subgroup.inclusion (AC.Joint.kernel_le s t hf))

/-- The differences used in the geometric quotient are precisely
the moving subspace for the entire joint kernel. -/
theorem kernel_moving (t : Cover H P) (hf : f ∈ AC.incident P C A.base j) :
    AC.relations A f = moving (jointKernelAction t A hf) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨g,hg,y,rfl⟩
    exact Submodule.subset_span ⟨⟨g.val,hg⟩,y,by trivial,rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨g,y,_,rfl⟩
  exact Submodule.subset_span ⟨⟨g.val,AC.Joint.kernel_le s t hf g.prop⟩,g.prop,y,rfl⟩

/-- Twisting the original source restricts to the full orientation
of the joint kernel, including in the metaplectic row. -/
theorem kernel_determinant (t : Cover H P) (hf : f ∈ AC.incident P C A.base j) :
    jointKernelAction t (determinantEntry A) hf =
      OrbitFibre.Bundle.twist (jointKernelAction t A hf) (PolarOrbit.Bundle.orientation s f) := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro x
  change s.vacuum g.val • (character s 1 1 g.val • A.action (Subgroup.inclusion (AC.Joint.kernel_le s t hf) g) x) =
    character s 1 1 g.val • (s.vacuum g.val • A.action (Subgroup.inclusion (AC.Joint.kernel_le s t hf) g) x)
  exact smul_comm _ _ _

theorem incident_data (hd : P.IsHoweDual C) (hr : DualPart.RegularDescent xs (finrank ℂ V))
    {i : (orbitRanks C (DualPart.momentDescent xs (finrank ℂ V))).points}
    (hf : f ∈ AC.incident P C i j) : PolarOrbit.Bundle.Incident P C xs f :=
  ⟨hd,hf.1,hf.2.1.symm ▸ (orbitRanks P xs).column _ j.prop,
    hf.2.2.symm ▸ (orbitRanks C _).column _ i.prop,hr⟩

end BMSZ.Homogeneous
