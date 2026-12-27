import CombUnipotent.Theory.TypeAPacketFair
import CombUnipotent.Theory.TypeAPacketLinearTable

/-! # Construction 2.1 from the smooth type A inputs -/

noncomputable section

namespace BMSZ.Theory.TypeAPacket
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open scoped ComplexConjugate

open UnitaryLift GoodUnitary.Fair Covariant.Signature

/-- The already proved weakly fair models can be used in the local ledger. -/
def withFair (D : LocalData) : LocalData := {D with
  unitaryPackets := D.unitaryPackets ∪ {U | Nonempty (GoodUnitary.Fair.Models U)} }

instance withFairAssumptions {D : LocalData} [h : LocalAssumptions D] :
    LocalAssumptions (withFair D) where
  __ := h
  unitaryFair C hc := by
    rcases hc with h₁|h₂|h₃
    · exact h.unitaryFair C (Or.inl h₁)
    · exact h.unitaryFair C (Or.inr h₂)
    · exact h₃

theorem genuine_test {G : Type} [Group G] {cv : Bool} {pq : Signs}
    (e : G ≃* group (cv,pq)) (X : Action G) :
    (unitary e).Genuine X ↔
      (cv = true → ∀ v, X.act (e.symm (signPoint cv pq)) v = -v) := by
  cases cv with
  | false => exact ⟨fun _ h ↦ by contradiction,fun _ ↦ linear_genuine e X⟩
  | true => simpa [signPoint] using cover_genuine e X

namespace UnitaryFamily.Place
variable {C : UnitaryFamily} {xs : DualPart} {hs : xs.SortedGE} {cv : Bool} {pq : Signs}
  {P : A.Unitary hs cv pq} {E : C.Place P} {F : Derived}
  (hv : Vogan F) (h : ∀ t, Nonempty (Columns C F t)) (c : E.Counting) (hm : E.AllSeries)
include hv h c hm

/-- The two unitary rows. Only already proved geometric instances are
added to the original scope. -/
theorem table (D : LocalData) [LocalAssumptions D] (ht : TypeA.Good cv xs → E.problem.TopCells) :
    Table21 (verified (withFair D)) (.unitary C.data xs cv pq) (some (unitaryCount cv xs pq)) :=
  hm.nativeTable (Or.inr (Or.inr ⟨fair hv h⟩)) c ht

/-- The direct implication to Theorem 2.1, independent of any original
scope and of the full group's good-parity top-cell theorem. -/
theorem positive (x : C.data.Packet (cv,pq) xs) :
    Unitarizable (C.M.rep (cv,pq) x.val) := by
  apply GoodUnitary.direct (fair hv h).standard hs P.positive _ _ x
  · intro hn
    rw [← E.count c.filtration c.families c.cartans]
    let : Fintype (C.data.Packet (cv,pq) xs) := E.problem.model.irreds
    exact Nat.card_pos
  · intro g b s hb hl
    obtain ⟨S,hS⟩ := hm g b s hb hl
    have fit := le_trans (Nat.le_add_right _ _) hl
    obtain ⟨a,ha⟩ := hS.classification c fit
    exact ⟨S.reduction fit,rfl,rfl,rfl,⟨S.mixed fit⟩,fun u ↦
      ⟨a.symm u,(ha _ _).mpr (a.apply_symm_apply u)⟩⟩

theorem count_and_form :
    Nat.card (C.Packet (cv,pq) xs) = unitaryCount cv xs pq ∧
      ∀ x : C.Packet (cv,pq) xs, Unitarizable (C.M.rep (cv,pq) x.val) :=
  ⟨(Nat.card_congr (C.classes _ _)).trans (E.count c.filtration c.families c.cartans),
    fun x ↦ positive hv h c hm (C.classes _ _ x)⟩

theorem action_form (a : (C.frame (cv,pq)).Atlas (C.M.rep (cv,pq)))
    (d : (C.frame (cv,pq)).Differentiated) {X : Action (C.M.G (cv,pq))}
    (hx : X ∈ (C.frame (cv,pq)).cw) (hi : X.Simple)
    (hz : cv = true → ∀ v,
      X.act ((C.coordinates (cv,pq)).symm (signPoint cv pq)) v = -v)
    (q : (C.frame (cv,pq)).Regular X)
    (hk : ∀ r ∈ (C.frame (cv,pq)).ideal xs, ∀ v, q.d r v = 0) :
    Unitarizable X :=
  a.unitarizable d ⟨⟨hx,(genuine_test (C.coordinates (cv,pq)) X).mpr hz,hi⟩,q,hk⟩
    (count_and_form hv h c hm).2

end UnitaryFamily.Place

end BMSZ.Theory.TypeAPacket
