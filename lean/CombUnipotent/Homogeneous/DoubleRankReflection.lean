import CombUnipotent.Homogeneous.DoubleRankKernel

/-! # Both sizes of the joint kernel on a genuine stabilizer module -/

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

/-- The complement vanishes, so the normalized source action is trivial.
There is no requirement that the matrix cover be faithful. -/
theorem kernel_naive_rank (t : Cover H P)
    (hs : AC.ClassicalCover s) (hg : GenuineFibre s (orbitRanks C _) A.base A.action)
    (hi : PolarOrbit.Bundle.Incident P C xs f) (hf : f ∈ AC.incident P C A.base j)
    (hn : finrank ℂ V = xs.tail.sum) :
    finrank ℂ (A.space ⧸ AC.relations A f) = finrank ℂ A.space := by
  rw [kernel_moving t hf]
  refine (OrbitFibre.Bundle.trivialEquiv fun g ↦ ?_).finrank_eq
  exact twist_kernel hs hg (g := Subgroup.inclusion (AC.Joint.kernel_le s t hf) g)
    (PolarOrbit.Bundle.no_complement hi.kernel (by rw [hi.defect,hn,Nat.sub_self]) g)

/-- In defect one the determinant sign is onto on the joint kernel,
and every element of its kernel acts trivially after the vacuum twist. -/
theorem kernel_reflection (t : Cover H P)
    (hs : AC.ClassicalCover s) (hg : GenuineFibre s (orbitRanks C _) A.base A.action)
    (hi : PolarOrbit.Bundle.Incident P C xs f) (hf : f ∈ AC.incident P C A.base j)
    (hG : Good b xs (finrank ℂ V)) (hn : finrank ℂ V ≠ xs.tail.sum) :
    OrbitFibre.Bundle.Reflects (jointKernelAction t A hf) (PolarOrbit.Bundle.orientation s f) := by
  have hr : finrank ℂ (ker (P.bilAdjoint C f)) = 1 := by
    rw [hi.defect]
    have := hG.extra
    have := hG.le
    omega
  refine ⟨?_,PolarOrbit.Bundle.orientation_negative hi.kernel hi.dual hi.polar hr s t,?_⟩
  · intro g
    rw [PolarOrbit.Bundle.orientation_apply]
    exact det_form C.B C.nondegenerate (s.compact g.val).1
  intro g hg'
  exact twist_kernel hs hg (g := Subgroup.inclusion (AC.Joint.kernel_le s t hf) g)
    (PolarOrbit.Bundle.orientation_kernel hi.kernel hr t g hg')

/-- The two determinant tests together account for the entire
fibre, independently of the two eigenspace dimensions. -/
theorem kernel_pair_rank (t : Cover H P)
    (hs : AC.ClassicalCover s) (hg : GenuineFibre s (orbitRanks C _) A.base A.action)
    (hi : PolarOrbit.Bundle.Incident P C xs f) (hf : f ∈ AC.incident P C A.base j)
    (hG : Good b xs (finrank ℂ V)) (hn : finrank ℂ V ≠ xs.tail.sum) :
    finrank ℂ (A.space ⧸ AC.relations A f) +
      finrank ℂ ((determinantEntry A).space ⧸ AC.relations (determinantEntry A) f) =
        finrank ℂ A.space := by
  rw [kernel_moving t hf,kernel_moving (A := determinantEntry A) t hf,kernel_determinant t hf]
  exact (kernel_reflection t hs hg hi hf hG hn).rank_pair

end BMSZ.Homogeneous
