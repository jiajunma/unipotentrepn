import CombUnipotent.Homogeneous.VacuumPoints
import CombUnipotent.Homogeneous.VerticalData

/-! # The two presentations of a middle class in (4.22) -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}
  {O : OrbitRanks V xs} {b : Analysis.Kind} {η : G →* ℂ}
  {t : Cover G C} {x : Module.End ℂ V}
  [FiniteDimensional ℂ V]
  (h : s.rep = t.rep) (a : Correction s η) (d : Correction t η)

open Stabilizer Graded.Levi Orbit.MYD _root_.ILS

variable (hs : AC.ClassicalCover s) (ht : AC.ClassicalCover t)
  (hb : Realizes C b)

theorem changeData_inverse (u : DataGroup s xs) :
    changeData h.symm d a ht hs hb (changeData h a d hs ht hb u) = u := by
  ext z
  rw [changeData_apply,changeData_apply,changePoint_inverse]

theorem changeData_nonneg {u : DataGroup s xs} (hu : ∀ z, 0 ≤ u z)
    (z : classicalAOD t xs) : 0 ≤ changeData h a d hs ht hb u z := by
  rw [changeData_apply]
  exact hu _

theorem changeData_marks (u : DataGroup s xs) :
    dataMarks ht hb xs d (changeData h a d hs ht hb u) = dataMarks hs hb xs a u := by
  induction u using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | single z n =>
    obtain ⟨⟨i,e⟩,rfl⟩ := (classicalDatum hs hb xs).surjective z
    let J := (orbitRanks_placed C xs).index s
    rw [show Finsupp.single _ n =
        n • Finsupp.single (classicalDatum hs hb xs ⟨i,e⟩) (1 : ℤ) from
      (by rw [Finsupp.smul_single,smul_eq_mul,mul_one])]
    simp only [map_smul,changeData_single,changePoint_datum,dataMarks_single]
    exact congrArg (fun z ↦ n • Finsupp.single z (1 : ℤ))
      (changeDatum_label h a d hb (J.slice i) ((orbitRanks C xs).column i i.prop).nilpotent e)

theorem dataMarks_injective (hc : Correction s η) : Function.Injective (dataMarks hs hb xs hc) := by
  intro u v he
  exact vertical_injective hs hb hc (Subtype.ext he)

theorem changeData_unique (u : DataGroup s xs) (v : DataGroup t xs) :
    changeData h a d hs ht hb u = v ↔ dataMarks hs hb xs a u = dataMarks ht hb xs d v := by
  rw [← (dataMarks_injective ht hb (xs := xs) d).eq_iff,changeData_marks]

end BMSZ.Homogeneous
