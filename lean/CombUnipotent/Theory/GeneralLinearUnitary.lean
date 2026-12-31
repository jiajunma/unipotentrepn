import CombUnipotent.Theory.GeneralLinearUnitaryCover
import CombUnipotent.Theory.TypeAScoped

/-! # Construction, Theorem 2.1 for the real and quaternionic general linear groups -/

noncomputable section

namespace BMSZ.Theory.GLUnitary
open MeasureTheory BMSZ.Orbit
open scoped ComplexConjugate

open UnitaryLift TypeA
open GoodUnitary (Slots)

variable {D : LocalData} [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)] [hLinearModels : Fact (LocalData.LinearModelsOn D)] {L : A.Linear}

omit hVogan hLinearModels in
/-- A quaternionic packet can occur only with the precise halved blocks
of Counting §2.4. In that case the packet has just one member. -/
theorem quaternionic_packet (hL : A.Problem.linear L ∈ D.typeA)
    (hq : L.quaternionic = true) :
    Nonempty L.model.U ↔
    (∀ x ∈ L.rows, x % 2 = 0) ∧ quaternionBlocks L.rows = L.rows.map (· / 2) ∧
      Nat.card L.model.U = 1 := by
  have hc := A.Linear.count_eq hL
  rw [hq] at hc
  change Nat.card L.model.U = Nat.card (AH (diagram L.rows L.sorted)) at hc
  rw [eq_7_9 L.sorted] at hc
  constructor
  · intro hn
    have he : ∀ x ∈ L.rows, x % 2 = 0 := by
      by_contra he
      rw [ite_eq_right he] at hc
      exact Nat.card_pos.ne' hc
    exact ⟨he,ite_eq_left he,hc.trans (ite_eq_left he)⟩
  · rintro ⟨_,_,h⟩
    exact (Nat.card_pos_iff.mp (h.symm ▸ Nat.one_pos)).1

namespace Family
variable (F : Family L) (hL : A.Problem.linear L ∈ D.typeA) (hF : F ∈ D.linearFamilies L)

include hL hF

/-- Counting Theorem 2.12 and the normalized character model imply unitarity. -/
theorem unitary (x : L.model.U) : Unitarizable (F.rep x) :=
  F.unitary_of_surjective (hLinearModels.out F hF) (A.Linear.thm_2_12 hL).2 x

/-- In the metaplectic Levi use the genuine fourth-order twist from (2.6). -/
theorem covered_unitary (hr : L.quaternionic = false) (x : L.model.U) :
    Unitarizable (covered hr (F.rep x)) ∧
      ∀ v : (covered hr (F.rep x)).V,
        (covered hr (F.rep x)).act (deck (Slots L.rows)) v = -v :=
  ⟨GLUnitary.covered_unitary hr (F.unitary hL hF x),covered_deck hr _⟩

end Family

end BMSZ.Theory.GLUnitary
