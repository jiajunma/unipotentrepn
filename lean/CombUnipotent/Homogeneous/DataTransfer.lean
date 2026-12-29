import CombUnipotent.Homogeneous.DataClasses

/-! # The top arrow of the square in Proposition 9.4 -/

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

open Orbit.MYD _root_.ILS
variable {γ : RootType} {E F : ILS} {η : G →* ℂ} {ν : H →* ℂ}
  {a : (source C xs).points}
  {e : Cycle.Datum s ((source C xs).matrix a)}
  {d : Cycle.Datum (dualCover t) ((orbitRanks P xs).matrix j)}
  {v : AC.KGroup (dualCover t) xs}
  {m : MarkedCycle}


variable (hd : P.IsHoweDual C) (hr : DualPart.RegularDescent xs (finrank ℂ V))
  (hs : AC.ClassicalCover s) (ht : AC.ClassicalCover t)
  (hb : Realizes P b) (hv : Stabilizer.VacuumSquares s t C.gradingSignature P.gradingSignature)
  (hc : Correction (dualCover t) ν)

open Stabilizer

/-- Restrict the geometric lift to the free groups of admissible data. -/
def dataTransfer :
    DataGroup s (DualPart.momentDescent xs (finrank ℂ V)) →ₗ[ℤ] DataGroup (dualCover t) xs :=
  Finsupp.linearCombination ℤ (fun z ↦ (data_lift_line hd hr hs ht hb hv hc z).choose)

theorem dataTransfer_single (z : classicalAOD s (DualPart.momentDescent xs (finrank ℂ V))) :
    let u := dataTransfer hd hr hs ht hb hv hc (Finsupp.single z 1)
    (∀ y, 0 ≤ u y) ∧ dataClass (dual_classical ht) hb xs u =
        transfer hs ht (geometricLift hd hr hs ht)
          (dataClass hs (hb.dual hd) _ (Finsupp.single z 1)) := by
  dsimp only [dataTransfer]
  rw [Finsupp.linearCombination_single,one_smul]
  exact (data_lift_line hd hr hs ht hb hv hc z).choose_spec

theorem dataTransfer_class (u : DataGroup s (DualPart.momentDescent xs (finrank ℂ V))) :
    dataClass (dual_classical ht) hb xs (dataTransfer hd hr hs ht hb hv hc u) =
      transfer hs ht (geometricLift hd hr hs ht) (dataClass hs (hb.dual hd) _ u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | single z n =>
    rw [show Finsupp.single z n = n • Finsupp.single z (1 : ℤ) by
      rw [Finsupp.smul_single,smul_eq_mul,mul_one],map_smul,map_smul,map_smul,map_zsmul]
    exact congrArg (n • ·) (dataTransfer_single hd hr hs ht hb hv hc z).2

theorem dataTransfer_unique
    (A : DataGroup s (DualPart.momentDescent xs (finrank ℂ V)) →ₗ[ℤ] DataGroup (dualCover t) xs)
    (h : ∀ u, dataClass (dual_classical ht) hb xs (A u) =
      transfer hs ht (geometricLift hd hr hs ht) (dataClass hs (hb.dual hd) _ u)) :
    A = dataTransfer hd hr hs ht hb hv hc := by
  apply LinearMap.ext
  intro u
  exact dataClass_injective _ _ ((h u).trans (dataTransfer_class hd hr hs ht hb hv hc u).symm)

theorem dataTransfer_nonneg {u : DataGroup s (DualPart.momentDescent xs (finrank ℂ V))}
    (hu : ∀ z, 0 ≤ u z) (y : classicalAOD (dualCover t) xs) :
    0 ≤ dataTransfer hd hr hs ht hb hv hc u y := by
  rw [dataTransfer,Finsupp.linearCombination_apply,Finsupp.sum_apply,Finsupp.sum]
  refine Finset.sum_nonneg fun z _ ↦ ?_
  rw [_root_.smul_apply,smul_eq_mul]
  exact mul_nonneg (hu z) ((data_lift_line hd hr hs ht hb hv hc z).choose_spec.1 y)

end BMSZ.Homogeneous
