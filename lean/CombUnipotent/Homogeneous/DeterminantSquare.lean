import CombUnipotent.Homogeneous.DeterminantLabel
import CombUnipotent.Homogeneous.DeterminantData
import CombUnipotent.Homogeneous.DataValue

/-! # Formula (9.23) on virtual geometric data -/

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

variable (hc : Correction s η)
open _root_.ACResult

theorem twistData_twice (u : DataGroup s xs) :
    twistData hs hb hd p q (twistData hs hb hd p q u) = u := by
  ext z
  rw [twistData_apply,twistData_apply,twistPoint_twice]

theorem twistData_nonneg {u : DataGroup s xs} (hu : ∀ z, 0 ≤ u z)
    (z : classicalAOD s xs) : 0 ≤ twistData hs hb hd p q u z := by
  rw [twistData_apply]
  exact hu _

theorem twistData_value (e : Stabilizer.Data s (orbitRanks C xs)) :
    dataValue s xs (twistData hs hb hd p q
        (Finsupp.single (classicalDatum hs hb xs e) 1)) =
      linePoint hs (O := orbitRanks C xs) ⟨e.1,twistDatum hd p q e.2⟩ := by
  rw [twistData_single,twistPoint_datum,dataValue_single,classicalDatum_val]

include he in
/-- The geometric determinant operation has exactly the indicated
signs on the marked group, also on virtual differences. -/
theorem twistData_marks (u : DataGroup s xs) :
    dataMarks hs hb xs hc (twistData hs hb hd p q u) =
      linearTwist ((-1)^p) ((-1)^q) (dataMarks hs hb xs hc u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | single z n =>
    obtain ⟨⟨i,e⟩,rfl⟩ := (classicalDatum hs hb xs).surjective z
    let J := (orbitRanks_placed C xs).index s
    have h := twistDatum_label hb hd he p q hc (J.slice i)
      ((orbitRanks C xs).column i i.prop).nilpotent e
    rw [show Finsupp.single _ n =
        n • Finsupp.single (classicalDatum hs hb xs ⟨i,e⟩) (1 : ℤ) from
      (by rw [Finsupp.smul_single,smul_eq_mul,mul_one])]
    simp only [map_smul,twistData_single,twistPoint_datum,dataMarks_single]
    exact congrArg (n • ·) h

end BMSZ.Homogeneous
