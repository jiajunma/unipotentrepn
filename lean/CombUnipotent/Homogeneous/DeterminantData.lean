import CombUnipotent.Homogeneous.DeterminantFibre
import CombUnipotent.Homogeneous.DataClasses

/-! # The determinant involution on the free group of admissible classes -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}
  {O : OrbitRanks V xs} {b : Analysis.Kind} {η : G →* ℂ}
  [FiniteDimensional ℂ V] (hs : AC.ClassicalCover s) (hb : Realizes C b)

open Orbit.MYD _root_.ILS Characters Graded.Levi

variable {x : Module.End ℂ V} (hd : C.d = 1) (he : C.ε = 1)
  (p q : ℕ)

def twistPoint (hs : AC.ClassicalCover s) (hb : Realizes C b) (hd : C.d = 1)
    (p q : ℕ) (z : classicalAOD s xs) : classicalAOD s xs :=
  let e := (classicalDatum hs hb xs).symm z
  classicalDatum hs hb xs ⟨e.1,twistDatum hd p q e.2⟩

theorem twistPoint_datum (e : Stabilizer.Data s (orbitRanks C xs)) :
    twistPoint hs hb hd p q (classicalDatum hs hb xs e) =
      classicalDatum hs hb xs ⟨e.1,twistDatum hd p q e.2⟩ := by
  exact congrArg (fun d : Stabilizer.Data s (orbitRanks C xs) ↦
    classicalDatum hs hb xs ⟨d.1,twistDatum hd p q d.2⟩)
      ((classicalDatum hs hb xs).symm_apply_apply e)

theorem twistPoint_twice (z : classicalAOD s xs) :
    twistPoint hs hb hd p q (twistPoint hs hb hd p q z) = z := by
  obtain ⟨⟨i,e⟩,rfl⟩ := (classicalDatum hs hb xs).surjective z
  rw [twistPoint_datum,twistPoint_datum,twistDatum_twice]

def twistData (hs : AC.ClassicalCover s) (hb : Realizes C b) (hd : C.d = 1)
    (p q : ℕ) : DataGroup s xs →ₗ[ℤ] DataGroup s xs :=
  Finsupp.lmapDomain ℤ ℤ (twistPoint hs hb hd p q)

theorem twistData_single (z : classicalAOD s xs) (n : ℤ) :
    twistData hs hb hd p q (Finsupp.single z n) = Finsupp.single (twistPoint hs hb hd p q z) n :=
  Finsupp.mapDomain_single

theorem twistData_apply (u : DataGroup s xs) (z : classicalAOD s xs) :
    twistData hs hb hd p q u z = u (twistPoint hs hb hd p q z) := by
  induction u using Finsupp.induction_linear with
  | zero => rw [map_zero]; rfl
  | add _ _ hx hy => simp only [map_add,add_apply,hx,hy]
  | single a n =>
    rw [twistData_single,Finsupp.single_apply,Finsupp.single_apply]
    apply if_congr _ rfl rfl
    exact (show Function.Involutive (twistPoint hs hb hd p q) from
      twistPoint_twice hs hb hd p q).eq_iff.symm

end BMSZ.Homogeneous
