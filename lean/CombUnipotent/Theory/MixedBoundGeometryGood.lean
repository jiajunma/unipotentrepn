import CombUnipotent.Theory.MixedBoundGeometryBound

/-! # The good-parity maximal ideal on a smooth realization -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.QuotientDual
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodParameter
open scoped Classical ComplexConjugate
open Orbit DualPart Counting Module

variable {S : Stage} (u : OrbitFrame S)


variable {D : LocalData} [LocalAssumptions D] (P : Central.Parameters D S)
  (A : P.Action)
  (d : S.toClassicalGroup.CoverData)
  (hcy : S.cycles = lines d u.orbit)
  (ho : OrbitInput S.rows (root S.sig.kind))
  (e : Estimates u P)

include u P A d hcy ho e in
theorem bounded_good (he : S.ideal = P.left) : OrbitFrame.BoundedBK S := by
  rintro Y hc hg ⟨v,hv⟩ ht hi hz
  rw [hcy] at hv
  have ha := bounded u P A Y d ho.dualOrbit e hc ht hi hz hg ⟨v,hv.1⟩
  rw [GoodParameter.singular P ho] at ha
  rw [dense Y hc,he,(Annihilator.maximal P.left_max).mp ha]

end BMSZ.Theory.MixedBound
