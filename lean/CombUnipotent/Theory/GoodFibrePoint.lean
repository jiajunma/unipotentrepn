import CombUnipotent.Theory.GoodFibreSignature

/-! # The compact orbit of the zero matrix has one point -/

noncomputable section

namespace BMSZ.Theory.GoodFibre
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
open GoodOrigin
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

variable {S : Stage} (hd : S.sig.dim ≤ 1) {ys : DualPart}
  (hc : HasColumns (0 : Module.End ℂ S.V) ys)

include hc in
theorem zero (i : (Cycle.orbitRanks S.space ys).points) :
    (Cycle.orbitRanks S.space ys).matrix i = 0 := by
  have e := ((Cycle.orbitRanks S.space ys).column i i.prop 1).trans (hc 1).symm
  rw [powerRank,powerRank,pow_one,pow_one,LinearMap.range_zero] at e
  simp only [finrank_bot] at e
  have hs := Module.finrank_zero_iff.mp e
  apply LinearMap.ext
  intro v
  exact congrArg Subtype.val (Subsingleton.elim
    (⟨_,v,rfl⟩ : LinearMap.range ((Cycle.orbitRanks S.space ys).matrix i)) 0)

include hc hd in
def representative : (Cycle.orbitRanks S.space ys).points :=
  ⟨Orbit.SYD.point (unsigned S).unmark,Cycle.orbitRanks_mem.mpr
    ⟨0,S.space.p.zero_mem,hc,unsigned S,fits hd,rfl⟩⟩

include hc hd in
theorem unique (i : (Cycle.orbitRanks S.space ys).points) :
    i = representative hd hc := by
  apply Subtype.ext
  let J := index S.toClassicalGroup ys
  have h := J.fits i
  rw [zero hc] at h
  rw [← J.signed i]
  exact (Graded.point_iff h (fits hd)).mpr (fun _ _ _ ↦ rfl)

end BMSZ.Theory.GoodFibre
