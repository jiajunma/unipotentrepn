import CombUnipotent.Homogeneous.VacuumTransfer
import CombUnipotent.Homogeneous.DeterminantSquare

/-! # Transitivity of changes of presentation and compatibility with sign twists -/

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

theorem changeData_self (u : DataGroup s xs) : changeData rfl a a hs hs hb u = u := by
  apply dataMarks_injective hs hb a
  rw [changeData_marks]

theorem changeData_comp {r : Cover G C} (l : t.rep = r.rep) (f : Correction r η)
    (hr : AC.ClassicalCover r) (u : DataGroup s xs) :
    changeData l d f ht hr hb (changeData h a d hs ht hb u) =
      changeData (h.trans l) a f hs hr hb u := by
  apply dataMarks_injective hr hb f
  rw [changeData_marks,changeData_marks,changeData_marks]

include a d in
theorem changeData_twist (hd : C.d = 1) (he : C.ε = 1) (p q : ℕ) (u : DataGroup s xs) :
    changeData h a d hs ht hb (twistData hs hb hd p q u) =
      twistData ht hb hd p q (changeData h a d hs ht hb u) := by
  apply dataMarks_injective ht hb d
  rw [changeData_marks,twistData_marks hs hb hd he p q a,twistData_marks ht hb hd he p q d,
    changeData_marks]

end BMSZ.Homogeneous
