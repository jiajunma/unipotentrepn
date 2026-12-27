import CombUnipotent.Theory.TypeAPacketReindex

/-! # Unitary wall models on the smooth packet -/

noncomputable section

namespace BMSZ.Theory.TypeAPacket
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open scoped ComplexConjugate

open UnitaryLift
namespace UnitaryFamily
variable {xs : DualPart} {hs : xs.SortedGE} {cv : Bool} {pq : Signs}
  {P : A.Unitary hs cv pq} {C : UnitaryFamily}

structure Place (C : UnitaryFamily) (P : A.Unitary hs cv pq) where
  r : WallReading P.model (C.Point (cv,pq) xs)
  geometry : C.Geometry (cv,pq) xs
  wf : C.data.Packet (cv,pq) xs → P.X
  top : Action (C.M.G (cv,pq)) → Set SYD

namespace Place
variable (E : C.Place P)

def labels : C.Point (cv,pq) xs ≃ C.data.Packet (cv,pq) xs :=
  (E.geometry.classes _).trans (C.classes _ _)

def index (w : P.model.Witness) : P.model.U ≃ C.data.Packet (cv,pq) xs :=
  (E.r.classes w).trans E.labels

/-- Use the actual packet as the index type, with the prescribed
wavefront data on smooth representatives. -/
abbrev problem : A.Unitary hs cv pq where
  positive := P.positive
  size := P.size
  model := E.r.native E.labels
  X := P.X
  cl := P.cl
  wf := E.wf
  topWF u := E.top (C.M.rep (cv,pq) u.val)

theorem witness (hf : P.model.Filtration) (hd : P.model.FamiliesA) :
    Nonempty E.problem.model.Witness := E.r.witness E.labels hf hd

theorem cartans (hc : P.Cartans) : E.problem.Cartans := hc

/-- The good-parity orbit input on the given representative at the point. -/
def Aligned (w : P.model.Witness) : Prop :=
  ∀ x, E.wf (E.index w x) = P.wf x

theorem cells (w : P.model.Witness) (ha : E.Aligned w) (ht : P.TopCells) :
    E.problem.TopCells := by
  obtain ⟨hi,hc,e,he⟩ := ht
  refine ⟨hi,hc,e,?_⟩
  intro u c hu
  change ((E.r.native E.labels).lift u).1 = c.val at hu
  have hu' := (congrArg Sigma.fst (E.r.native_lift E.labels w u)).symm.trans hu
  change E.wf u = P.cl (e c)
  exact (congrArg E.wf ((E.index w).apply_symm_apply u).symm).trans
    ((ha ((E.index w).symm u)).trans (he _ c hu'))

include E in
theorem count (hf : P.model.Filtration) (hd : P.model.FamiliesA) (hc : P.Cartans) :
    Nat.card (C.data.Packet (cv,pq) xs) = unitaryCount cv xs pq :=
  E.problem.count (E.witness hf hd).some hc

end Place
end UnitaryFamily

end BMSZ.Theory.TypeAPacket
