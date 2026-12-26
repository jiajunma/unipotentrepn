import CombUnipotent.Theory.Packet

/-! # Derivation of the packet count from the eight classical inputs -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.Symbols Counting.JInduction Counting.Continuation
open scoped Classical

namespace Packet
variable {P : Packet}

theorem Associated.attached {X : FDRep ℂ P.G} {a : P.L} (h : P.Associated X a)
    (F : Families P.res P.simple P.ε P.Ω)
    (hf : F.family = P.family) (hs : F.special = P.special) :
    F.Attached (realize X) a := by
  obtain ⟨ha,hb,⟨T⟩⟩ := h
  refine F.attach a (hs.symm ▸ ha) ?_ T.moves T.connected T.realGraph T.goldie T.descents
  intro l hl
  rw [hf]
  exact hb l hl

theorem WeakDuals.paired (h : P.WeakDuals)
    (F : Families P.res P.simple P.ε P.Ω)
    (hf : F.family = P.family) (hs : F.special = P.special) (c : P.C) :
    F.Paired (realize (P.cells c)) (P.attached c) := by
  obtain ⟨ha,X,b,hb,he⟩ := h c
  exact ⟨ha.attached F hf hs,X,b,hb.attached F hf hs,he⟩

/-- No packet cardinality, sum over the cell, or Cartan multiplicity
is used as a hypothesis. -/
theorem reduce_count (ht : P.Translation) (hf : P.Filtration) (ho : P.FamilyOrder)
    (hv : P.WeakDuals) (hl : P.Labeling) (hg : P.GeometricCut)
    (hs : P.Standard) (hc : P.CartanCharts) :
    Nat.card P.U = count P.xs P.s P.z P.i := by
  obtain ⟨e,_⟩ := ht
  obtain ⟨⟨total⟩,⟨slice⟩⟩ := hf
  obtain ⟨⟨F,he,ha⟩,hmono⟩ := ho
  obtain ⟨T,hT⟩ := hl
  have order : ∀ a b, F.family a ≤ F.family b → P.allowed a → P.allowed b := by
    rw [he]
    exact hmono
  have hp := hv.paired F he ha
  let D := F.cut P.allowed order P.cells P.attached total slice (fun c ↦ (hp c).1.2.1)
  have cutoff : T.Cutoff P.allowed := by
    unfold Catalogue.Cutoff
    rw [hT]
    exact hg
  have chart : P.table.Layout P.res T.code P.orbit P.i P.z := by rw [hT]; exact hc
  let := Fintype.ofFinite (DirectSupport P.orbit P.i)
  exact T.count_of_evaluation D e cutoff F
    (fun l m h ↦ ⟨order _ _ h.le,order _ _ h.ge⟩) hp (P.table.comparison T hs chart)

end Packet

end BMSZ.Theory
