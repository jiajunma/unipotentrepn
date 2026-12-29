import CombUnipotent.Homogeneous.DataTransfer

/-! # From the effective pairing to all virtual cycles -/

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

variable (hη : Correction s η)
  {φ : MarkedCycle →ₗ[ℤ] MarkedCycle}

include hd hr hs ht hb hv hc hη

theorem dataTransfer_marks
    (h : ∀ e : Stabilizer.Data s (source C xs),
      (geometricLift hd hr hs ht (atom e.2),
        φ (Finsupp.single (encode ((orbitRanks_placed C _).index s)
          (hb.dual hd) hη e) 1)) ∈ paired (dualCover t) (orbitRanks P xs) b ν)
    (e : Stabilizer.Data s (source C xs)) :
    dataMarks (dual_classical ht) hb xs hc (dataTransfer hd hr hs ht hb hv hc
        (Finsupp.single (classicalDatum hs (hb.dual hd) _ e) 1)) =
      φ (dataMarks hs (hb.dual hd) _ hη
        (Finsupp.single (classicalDatum hs (hb.dual hd) _ e) 1)) := by
  let J := (orbitRanks_placed P xs).index (dualCover t)
  obtain ⟨v,_,hv',he⟩ := paired_decompose (dual_classical ht) hb J hc _ (h e)
  let u : DataGroup s (DualPart.momentDescent xs (finrank ℂ V)) :=
    Finsupp.single (classicalDatum hs (hb.dual hd) _ e) 1
  have hx : dataTransfer hd hr hs ht hb hv hc u = v := by
    apply dataClass_injective (dual_classical ht) hb
    rw [dataTransfer_class]
    apply (classicalOrder (dual_classical ht) xs).injective
    exact ((transfer_at hs ht _ _).trans
      (congrArg (geometricLift hd hr hs ht) (dataClass_single hs (hb.dual hd) e))).trans hv'.symm
  rw [dataMarks_single,hx]
  exact he

/-- The commuting square on all integral combinations follows from the
paired comparison on one admissible datum at a time. -/
theorem marked_transfer
    (h : ∀ e : Stabilizer.Data s (source C xs),
      (geometricLift hd hr hs ht (atom e.2),
        φ (Finsupp.single (encode ((orbitRanks_placed C _).index s)
          (hb.dual hd) hη e) 1)) ∈ paired (dualCover t) (orbitRanks P xs) b ν)
    (u : DataGroup s (DualPart.momentDescent xs (finrank ℂ V))) :
    dataMarks (dual_classical ht) hb xs hc (dataTransfer hd hr hs ht hb hv hc u) =
      φ (dataMarks hs (hb.dual hd) _ hη u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | single z n =>
    obtain ⟨e,rfl⟩ := (classicalDatum hs (hb.dual hd) _).surjective z
    rw [show Finsupp.single _ n = n • Finsupp.single (classicalDatum hs (hb.dual hd) _ e)
      (1 : ℤ) from (by rw [Finsupp.smul_single,smul_eq_mul,mul_one])]
    simp only [map_smul,dataTransfer_marks hd hr hs ht hb hv hc hη h]

end BMSZ.Homogeneous
