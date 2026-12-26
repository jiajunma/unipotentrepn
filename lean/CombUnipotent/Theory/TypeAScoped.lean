import CombUnipotent.LocalAssumptions

/-! # Counting Theorems 2.12, 2.15, 2.16 and 7.5 with scoped local assumptions -/

noncomputable section

namespace BMSZ.Theory.A
open Orbit TypeA Counting Counting.JInduction Counting.Continuation Counting.Symmetric
open scoped Classical

variable {xs g b : DualPart} {p : ℕ} {hs : xs.SortedGE} {cv : Bool} {pq : Signs}

variable {D : LocalData} [LocalAssumptions D]

namespace Linear
variable {L : Linear} (h : Problem.linear L ∈ D.typeA)

include h in
theorem witness : Nonempty L.model.Witness :=
  L.model.combine (LocalAssumptions.aTranslation _ h) (LocalAssumptions.aFiltration _ h)
    (LocalAssumptions.aFamilies _ h)

include h in
theorem count_eq :
    Nat.card L.model.U = Nat.card (Paint L.quaternionic (diagram L.rows L.sorted)) :=
  L.count (witness h).some (LocalAssumptions.aCartans _ h)

include h in
theorem thm_2_12 : Function.Bijective L.parameter :=
  L.classification (witness h).some (LocalAssumptions.aCartans _ h) (LocalAssumptions.vogan _ h)

end Linear

namespace Unitary
variable {P : Unitary hs cv pq} (h : Problem.unitary P ∈ D.typeA)

include h
theorem witness : Nonempty P.model.Witness :=
  P.model.combine (LocalAssumptions.aTranslation _ h) (LocalAssumptions.aFiltration _ h)
    (LocalAssumptions.aFamilies _ h)

theorem count_eq : Nat.card P.model.U = unitaryCount cv xs pq :=
  P.count (witness h).some (LocalAssumptions.aCartans _ h)

theorem thm_2_15 (s : Split xs (required cv xs) g b) :
    Nat.card P.model.U = Nat.card (Shifted (diagram g s.sortedG) b.sum pq) :=
  (count_eq h).trans (TypeA.thm_2_15 hs P.positive s pq)

theorem no_split (hn : ¬∃ g b, Split xs (required cv xs) g b) :
    IsEmpty P.model.U := by
  have hz := (count_eq h).trans (TypeA.no_split hs hn pq)
  exact ⟨fun u ↦ have : Nonempty P.model.U := ⟨u⟩; Nat.card_pos.ne' hz⟩

theorem thm_7_5 (hg : Good cv xs) : ∃ f : P.model.U ≃ SignFixed (diagram xs hs) pq,
    ∀ u o, P.wf u = P.cl o ↔ f u = o :=
  P.wavefront_bijective (witness h).some hg (LocalAssumptions.topCells _ h hg)

theorem eq_7_11 (hg : Good cv xs) :
    Nat.card P.model.U = Nat.card (UnitFixed (diagram xs hs) pq) ∧
    Nat.card P.model.U = Nat.card (SignFixed (diagram xs hs) pq) :=
  BMSZ.Counting.Symmetric.eq_7_11 (witness h).some.evaluation
    (LocalAssumptions.aCartans _ h) P.positive hg

end Unitary

namespace Reduction
variable {J : Reduction}

theorem thm_2_16 (h : J ∈ D.reductions) (hf : Problem.unitary J.full ∈ D.typeA)
    (hg : Problem.unitary J.good ∈ D.typeA) :
    ∃ f : J.good.model.U ≃ J.full.model.U, ∀ x y, J.relates x y ↔ f x = y :=
  J.classify (Unitary.witness hf).some (Unitary.witness hg).some
    (LocalAssumptions.aCartans _ hf) (LocalAssumptions.aCartans _ hg)
    (LocalAssumptions.topCells _ hg J.s.required_good)
    (LocalAssumptions.lands _ h) (LocalAssumptions.barbasch _ h)

end Reduction

end BMSZ.Theory.A
