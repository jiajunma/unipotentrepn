import CombUnipotent.Theory.GoodSingletonRows

/-! # The good-parity theorem from the reduced geometric data -/

noncomputable section

namespace BMSZ.Theory.GoodSingleton
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower
open GoodCoinvariant Analysis.SectionTen.Moment.Cycle.Stabilizer
open FamilyBounds GoodParameter
open Analysis.Heisenberg Analysis.SectionTen

namespace Data

variable {D : LocalData} [LocalAssumptions D] {M : Models}
  {b : Catalog D M} {r : M.Registered D} (m : Data b r) (k : Parameter)

def label : Labels k.xs k.s k.z → M.A := m.rows.label k m.spaces

include m

theorem member (t : Labels k.xs k.s k.z) :
    b.Special r k (M.rep k.s k.z (m.label k t)) ∧
    UnitaryLift.Unitarizable (M.rep k.s k.z (m.label k t)) ∧
    (b.charts r).ac k.xs k.s k.z (m.label k t) = GoodPacket.prediction k.orbit k.z t := by
  have a := Catalog.category r m.smooth
  obtain ⟨x,hy,_⟩ := (transfer_families m.rows.families).entry a m.rows.scope
    (r.tower r.stable) m.spaces k.orbit (transfer_ideal (b.ideal r k)) t
  exact ⟨hy,x.unitary,x.cycle⟩

theorem row (w : b.Wall r k) :
    Paper.Row (b.scopeData r) (b.Special r k) (Construction.count k.xs k.s k.z) :=
  m.rows.evaluated k m.spaces w

/-- The class map sends a label to the actual computed representation. -/
theorem bijective (w : b.Wall r k) :
    Function.Bijective (fun t : Labels k.xs k.s k.z ↦
      Quotient.mk (Paper.iso (b.Special r k)) ⟨M.rep k.s k.z (m.label k t),(m.member k t).1⟩) := by
  obtain ⟨e,h,_⟩ := m.rows.labelled k m.spaces w
  refine Eq.mp (congrArg Function.Bijective (funext ?_)) e.bijective
  intro t
  obtain ⟨_,he⟩ := (h t).2
  exact he

/-- Unitarity tested directly by the invariant center and the associated
variety, with no hypothesis on a Pfaffian operator. -/
theorem unitary (cut : TwoSidedIdeal (b.stage k).R → Prop)
    (g : b.Geometry r k cut) (w : Problems D k {x : M.A // b.Invariant r k cut x})
    {Y : Action (M.G k.s k.z)} (hy : Y ∈ (M.atlas k.s k.z).cw) (hs : Y.Simple)
    (hg : Genuine (b.stage k).native.defining ((b.position k r).pull Y))
    {d : (b.stage k).R →ₐ[ℂ] Module.End ℂ Y.V}
    (e : Compatible (b.stage k).dirs ((b.position k r).pull Y) d)
    (c : Infinitesimal d (b.stage k).center.incl ((b.stage k).center.character k.xs))
    (h : cut (Annihilator.ideal d)) :
    UnitaryLift.Unitarizable Y :=
  Paper.theorem_2_1 (m.row k (b.wall r k cut g w))
    ((b.special_iff r k cut g hy hs hg e (Catalog.category r m.smooth)).mpr ⟨c,h⟩)

end Data

end BMSZ.Theory.GoodSingleton
