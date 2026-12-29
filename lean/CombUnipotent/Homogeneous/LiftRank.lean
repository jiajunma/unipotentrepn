import CombUnipotent.Homogeneous.LiftMultiplicity
import CombUnipotent.Homogeneous.ExtendedRank

/-! # The precise nonvanishing and rank formula for the geometric lift of a line -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {s : Cover G C} {t : Cover H P}
  {xs ys : DualPart} {b : Analysis.Kind}
  {i : (orbitRanks C ys).points} {j : (orbitRanks P xs).points}
  {f : W →ₗ[ℂ] V}

variable (hd : P.IsHoweDual C) (hr : DualPart.RegularDescent xs (finrank ℂ V))
  (hs : AC.ClassicalCover s) (ht : AC.ClassicalCover t)
open Fock OrbitFibre Orbit.Levi

/-- Read one orbit rank from an arbitrary complex class. -/
def orbitRank (s : Cover G C) (i : (orbitRanks C ys).points) :
    Classes (orbitBundles s ys) →ₗ[ℂ] ℂ :=
  LinearMap.liftBaseChange ℂ (((Algebra.linearMap ℤ ℂ).comp
    (FunLike.evalLinearMap ℤ ((orbitRanks C ys).points →₀ ℤ) i)).comp
      (orbitBundles s ys).weak)

theorem orbitRank_extend (x : AC.KGroup s ys) (i : (orbitRanks C ys).points) :
    orbitRank s i (AC.Bundles.extend hs ys x) =
      (((Stabilizer.full s (orbitRanks C ys)).weak x i : ℤ) : ℂ) := by
  rw [orbitRank,AC.Bundles.extend_pure,LinearMap.liftBaseChange_tmul,one_smul,
    comp_apply,comp_apply,FunLike.evalLinearMap_apply,← classicalOrder_rank hs,
    (classicalOrder hs ys).apply_symm_apply]
  rfl

variable (hv : Stabilizer.VacuumSquares s t C.gradingSignature P.gradingSignature)
  (hb : Realizes P b)
  {a : (orbitRanks C (DualPart.momentDescent xs (finrank ℂ V))).points}
  (e : Cycle.Datum s ((orbitRanks C (DualPart.momentDescent xs (finrank ℂ V))).matrix a))

include hv hb

theorem orbitLift_rank (j : (orbitRanks P xs).points) :
    orbitRank (dualCover t) j (orbitLift hd hr hs ht (linePoint hs ⟨a,e⟩)) =
      if occurs e j then 1 else 0 := by
  rw [← extend_line,orbitLift_extend,orbitRank_extend,
    lift_rank hd hr hv ht hb e (geometricLift_spec hd hr hs ht)]
  split <;> simp

theorem orbitLift_nonzero :
    orbitLift hd hr hs ht (linePoint hs ⟨a,e⟩) ≠ 0 ↔
      ∃ j : (orbitRanks P xs).points, occurs e j := by
  have hp := Stabilizer.admissible_nonneg (lift_line hd hr hv ht hb
    (geometricLift_spec hd hr hs ht) e)
  rw [← extend_line,orbitLift_extend,ne_eq,extend_vanishes _ hp]
  exact lift_line_nonzero hd hr hv ht hb e (geometricLift_spec hd hr hs ht)

end BMSZ.Homogeneous
