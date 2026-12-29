import CombUnipotent.Homogeneous.VacuumEquivalence
import CombUnipotent.Homogeneous.DataClasses

/-! # The change of vacuum on classes of admissible bundles -/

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

def changePoint (z : classicalAOD s xs) : classicalAOD t xs :=
  let e := (classicalDatum hs hb xs).symm z
  classicalDatum ht hb xs ⟨e.1,changeDatum h a d e.2⟩

theorem changePoint_datum (e : Stabilizer.Data s (orbitRanks C xs)) :
    changePoint h a d hs ht hb (classicalDatum hs hb xs e) =
      classicalDatum ht hb xs ⟨e.1,changeDatum h a d e.2⟩ :=
  congrArg (fun z : Stabilizer.Data s (orbitRanks C xs) ↦
    classicalDatum ht hb xs ⟨z.1,changeDatum h a d z.2⟩) ((classicalDatum hs hb xs).symm_apply_apply e)

theorem changePoint_inverse (z : classicalAOD s xs) :
    changePoint h.symm d a ht hs hb (changePoint h a d hs ht hb z) = z := by
  obtain ⟨⟨i,e⟩,rfl⟩ := (classicalDatum hs hb xs).surjective z
  rw [changePoint_datum,changePoint_datum,changeDatum_twice]

def changeData : DataGroup s xs →ₗ[ℤ] DataGroup t xs :=
  Finsupp.lmapDomain ℤ ℤ (changePoint h a d hs ht hb)

theorem changeData_single (z : classicalAOD s xs) (n : ℤ) :
    changeData h a d hs ht hb (Finsupp.single z n) =
      Finsupp.single (changePoint h a d hs ht hb z) n :=
  Finsupp.mapDomain_single

theorem changeData_apply (u : DataGroup s xs) (z : classicalAOD t xs) :
    changeData h a d hs ht hb u z = u (changePoint h.symm d a ht hs hb z) := by
  induction u using Finsupp.induction_linear with
  | zero => rw [map_zero]; rfl
  | add _ _ hx hy => simp only [map_add,add_apply,hx,hy]
  | single i n =>
    rw [changeData_single,Finsupp.single_apply,Finsupp.single_apply]
    apply if_congr _ rfl rfl
    constructor
    · rintro rfl
      exact changePoint_inverse _ _ _ _ _ _ _
    intro he
    rw [← he,changePoint_inverse]

end BMSZ.Homogeneous
