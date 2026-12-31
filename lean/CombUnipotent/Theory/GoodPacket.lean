import CombUnipotent.Theory.StarSeries

/-! # Theorems 2.4 and 3.16 for all six good-parity families -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Orbit.MYD _root_.ILS

variable {T : Tower} {C : Charts T} {M : LiftPlan}
  {xs : DualPart} {s : Kind}

/-- Use the same analytic construction in both parts of the tower. -/
structure GoodPacket (M : LiftPlan) (C : Charts T) where
  r : Recursion T
  ordinary : OrdinarySeries M C r
  star : StarSeries M C

namespace GoodPacket
variable (g : GoodPacket M C) (h : OrbitInput xs (root s)) (z : Signs)

def lift : Labels xs s z → C.Unip xs s z :=
  if q : quaternionic s then g.star.lift h q z else g.ordinary.lift h (Bool.eq_false_iff.mpr q) z

def prediction (t : Labels xs s z) : MarkedCycle :=
  if q : quaternionic s then putMarks (starEquiv h q z t).val
  else OrdinarySeries.prediction h (Bool.eq_false_iff.mpr q) z t

/-- Part (a) including the optional twist, before any use of a count. -/
theorem theorem_3_16_a (t : Labels xs s z) :
    C.Entry xs s z (g.lift h z t).val (prediction h z t) := by
  unfold lift prediction
  split
  · exact g.star.entry h _ z t
  · exact g.ordinary.entry_at h _ z t

variable {D : LocalData} [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]

/-- Part (b) exhausts the specified packet. Part (a) then applies to
every class, including when the packet is empty. -/
theorem theorem_3_16 (hs : T.SourceUnique) (a : Full D (C.Unip xs s z) xs s z) :
    C.Classification xs s z (g.lift h z) (prediction h z) := by
  apply Charts.classify _ (g.theorem_3_16_a h z)
  unfold lift
  split
  · rename_i q
    have hq := (g.star.theorem_3_16 h q z a).1
    exact ⟨hq.bijective,hq.cardinal⟩
  · rename_i q
    have hr := g.ordinary.theorem_3_16 h (Bool.eq_false_iff.mpr q) z hs a
    exact ⟨hr.bijective,hr.cardinal⟩

include g h in
theorem theorem_2_1_good (hs : T.SourceUnique) (a : Full D (C.Unip xs s z) xs s z) :
    C.Unitarity xs s z := (g.theorem_3_16 h z hs a).unitary

end GoodPacket

end BMSZ.Theory
