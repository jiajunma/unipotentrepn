import CombUnipotent.Theory.GoodPrimitiveSupport
import CombUnipotent.Analysis.IntegralCycleFamilyRecognition

/-! # Unconditional orbit tests for the small geometric frames -/

noncomputable section

namespace BMSZ.Theory.GoodPrimitive
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalSpace ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodOrigin GoodFibre
open Annihilator
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open

variable {S : Stage} (d : S.toClassicalGroup.CoverData) (hd : S.sig.dim ≤ 1)
  {ys : DualPart} (e : S.cycles = lines d ys)

/-- The real group fixes the lifted paths and the points of the dual orbit. -/
def frame : OrbitFrame S := ⟨d.finite⟩

variable {D : LocalData} [LocalAssumptions D]

include hd e in
theorem primitive (hc : HasColumns (0 : Module.End ℂ S.V) (frame d).orbit)
    (P : Central.Parameters D S) (ho : OrbitInput S.rows (root S.sig.kind))
    (ha : S.ideal = P.left) : (frame d).PrimitiveTheory := by
  apply (frame d).of_good ho
  constructor
  · intro X _ _ _ t v δ h hn _ c hi
    rw [e] at h
    have := h.1.2.1.group
    have := h.1.2.1.poly
    have := h.1.2.1.separated
    have := Moment.separating (X := X)
    exact bk d hd c P ho ha hi
  · intro X _ _ _ t v δ h hn hi _ _
    rw [e] at h
    have := h.1.2.1.group
    have := h.1.2.1.poly
    have := h.1.2.1.separated
    exact vogan d hd t hi hc

end BMSZ.Theory.GoodPrimitive
