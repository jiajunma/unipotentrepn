import CombUnipotent.Theory.JAMSMinimalOrdered

/-! # The genuine action at the minimal partition -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.InducedUnitary
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ.Theory.Paper.JAMS.RankTwo BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ.Theory.Paper.JAMS.PolarPath
open scoped Real ComplexConjugate
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Opposition
open scoped Matrix.Norms.Operator
open BMSZ.Theory.Paper.JAMS.Family
open MeasureTheory Filter Topology
open BMSZ.Theory.UnitaryLift
open scoped Matrix
open BMSZ.Theory.Paper.JAMS.Highest

theorem minimal_genuine_unitary {z : Signs} {X : Action (Unitary true z)} (hn : 3 ≤ z.1+z.2) (h :
    SpecialUnitary true z [z.1+z.2-1,1] X) :
    UnitaryLift.Unitarizable X := by
  obtain ⟨d,ht,hd,_,he,hr,hm,hz,B,hc,hp,hx,_,hA,hB,hor⟩ := genuine_extremal_form hn h
  obtain ⟨ha,hb,hab,ho⟩ := minimal_standard_order true z
  have hs := minimal_standard_signs z
  apply minimal_with_haar
  intro inst bor μ hμ
  haveI : μ.IsHaarMeasure := hμ
  rcases hor with ⟨hw,h0⟩ | ⟨hnw,_,h0⟩
  · exact minimal_ordered_unitary ht hd h.1.2.1 μ ha hb hab ho hs hr hm hz he B hc hp hx hA hB hw h0
  · obtain ⟨hba,hz',ho'⟩ := minimal_reverse_order (X := X) (d := d) ho hab hz
    have hw' := minimal_negative_transfers (X := X) (d := d) (a := (fun i : Fin z.1 ↦ finSumFinEquiv (Sum.inl i : Fin z.1 ⊕ Fin z.2))) (b := (fun j : Fin z.2 ↦ finSumFinEquiv (Sum.inr j : Fin z.1 ⊕ Fin z.2))) B hz hnw
    exact minimal_ordered_unitary ht hd h.1.2.1 μ hb ha hba ho'
      (minimal_opposite_order (z := z) (a := (fun i : Fin z.1 ↦ finSumFinEquiv (Sum.inl i : Fin z.1 ⊕ Fin z.2))) (b := (fun j : Fin z.2 ↦ finSumFinEquiv (Sum.inr j : Fin z.1 ⊕ Fin z.2))) hs) hr hm hz' he B hc hp hx hB hA hw' h0

end BMSZ.Theory.Paper.JAMS
