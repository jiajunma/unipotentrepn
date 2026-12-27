import CombUnipotent.Cartans.FamilyPacket
import CombUnipotent.Theory.PacketProof

/-! # The packet count in signed Cartan coordinates -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open Orbit Symbols Continuation
open scoped Classical

namespace OrbitTable.Geometry
variable {G V : Type} [Group G] {T U : OrbitTable G} (E : T.Geometry U)

theorem term (c : T.C) (g : G) : T.term c g = U.term (E.orbits c) g := by
  have he := (E.row c).one.character g
  rw [Fintype.sum_unique] at he
  exact he

include E in
theorem standard_iff [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) : T.Standard ρ ↔ U.Standard ρ := by
  unfold Standard
  refine forall_congr' fun g ↦ ?_
  rw [Fintype.sum_equiv E.orbits (fun c ↦ T.term c g) (fun c ↦ U.term c g)
    (fun c ↦ E.term c g)]

end OrbitTable.Geometry

end BMSZ.Counting.Cartans

namespace BMSZ.Theory.Packet
open Counting Counting.JInduction Counting.Continuation

variable {P : Packet}


/-- Changing only the Cartan coordinates leaves the given real and complex
cell graphs, edges and Goldie data unchanged. -/
theorem Associated.withCartans {X : FDRep ℂ P.G} {a : P.L}
    (h : P.Associated X a) : P.withCartans.Associated X a := by
  obtain ⟨ha,hm,⟨D⟩⟩ := h
  exact ⟨ha,hm,⟨{
    I := D.I
    Z := D.Z
    K := D.K
    E := D.E
    doubleCell := D.doubleCell
    moves := D.moves
    connected := D.connected
    realGraph := D.realGraph
    complexGraph := D.complexGraph
    goldie := D.goldie
    descents := D.descents }⟩⟩

theorem WeakDuals.withCartans (hv : P.WeakDuals) : P.withCartans.WeakDuals := by
  intro c
  obtain ⟨h,X,b,hX,e⟩ := hv c
  exact ⟨h.withCartans,X,b,hX.withCartans,e⟩

theorem standard_of_frames (h : P.CartanFrames) : P.Standard ↔ P.withCartans.Standard := by
  obtain ⟨E⟩ := h
  exact E.standard_iff (realize P.whole)

/-- With the standard formula already in signed coordinates no
additional hypothesis about real parameters or source lists occurs. -/
theorem reduce_with_cartans (ht : P.Translation) (hf : P.Filtration) (ho : P.FamilyOrder)
    (hv : P.WeakDuals) (hg : P.GeometricCut) (hs : P.withCartans.Standard) :
    Nat.card P.U = count P.xs P.s P.z P.i :=
  reduce_count (P := P.withCartans) ht hf ho hv.withCartans hg hs P.computed_charts

theorem reduce_with_frames (ht : P.Translation) (hf : P.Filtration) (ho : P.FamilyOrder)
    (hv : P.WeakDuals) (hg : P.GeometricCut) (hs : P.Standard) (h : P.CartanFrames) :
    Nat.card P.U = count P.xs P.s P.z P.i :=
  reduce_with_cartans ht hf ho hv hg ((standard_of_frames h).mp hs)

end BMSZ.Theory.Packet
