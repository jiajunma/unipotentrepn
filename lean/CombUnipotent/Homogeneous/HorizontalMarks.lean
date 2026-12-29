import CombUnipotent.Homogeneous.VerticalData
import CombUnipotent.Homogeneous.OrdinaryEntry

/-! # The bottom homomorphism on the full marked fibres -/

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
  (hb : Realizes P b)
  (hw : Analysis.RootDensity.Valid b.dual C.gradingSignature.1 C.gradingSignature.2)
  (hz : Analysis.RootDensity.Valid b P.gradingSignature.1 P.gradingSignature.2)
  (hp : Partition (BMSZ.Orbit.orthogonal b) xs) (hxs : xs.sum = finrank ℂ W)

open Stabilizer

open MYD.Theta

include hd hb hp hxs in
theorem marked_fibre_map {u : MarkedCycle}
    (hu : u ∈ fibreSpan b.dual (DualPart.momentDescent xs (finrank ℂ V)) C.gradingSignature) :
    MYD.formula b xs C.gradingSignature P.gradingSignature u ∈
      fibreSpan b xs P.gradingSignature := by
  rw [← C.gradingSignature_sum] at hu
  by_cases hq : quaternionic b
  · have ht' : MYD.formula b xs C.gradingSignature P.gradingSignature =
        starTheta b xs P.gradingSignature
          (C.gradingSignature.1 + C.gradingSignature.2 - xs.tail.sum) := by
      cases b <;> first | rfl | contradiction
    rw [ht']
    exact starTheta_maps hq hp C.gradingSignature
      (P.gradingSignature_sum.trans hxs.symm) hb.row.allowed ⟨u,hu,rfl⟩
  obtain ⟨γ,rfl⟩ : ∃ γ, b = ordinary γ := by
    cases b with
    | B => exact ⟨.Bplus,rfl⟩
    | C => exact ⟨.C,rfl⟩
    | D => exact ⟨.D,rfl⟩
    | M => exact ⟨.M,rfl⟩
    | _ => contradiction
  exact (quotient_table hd hb hp hxs).target u hu

/-- Restriction of the corrected formulas to the source and target of (9.30). -/
def horizontal (hd : P.IsHoweDual C) (hb : Realizes P b)
    (hp : Partition (BMSZ.Orbit.orthogonal b) xs) (hxs : xs.sum = finrank ℂ W) :
    fibreSpan b.dual (DualPart.momentDescent xs (finrank ℂ V)) C.gradingSignature →ₗ[ℤ]
      fibreSpan b xs P.gradingSignature :=
  ((MYD.formula b xs C.gradingSignature P.gradingSignature).comp
    (fibreSpan b.dual (DualPart.momentDescent xs (finrank ℂ V))
      C.gradingSignature).subtype).codRestrict _ (fun u ↦ marked_fibre_map hd hb hp hxs u.prop)

end BMSZ.Homogeneous
