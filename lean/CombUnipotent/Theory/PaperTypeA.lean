import CombUnipotent.Theory.TypeAScoped
import CombUnipotent.CountingProof.ATowerPaperCount

/-! # The local type A packets counted directly by paper assignments and tower traces -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

namespace A
open TypeA

variable {D : LocalData} [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)]

namespace Linear
variable {L : Linear}

def assignments (L : Linear) :=
  L.parameter ∘ (Paper.glEquiv L.quaternionic L.rows L.sorted)

theorem assignments_bijective (h : Problem.linear L ∈ D.typeA) :
    Function.Bijective L.assignments :=
  (thm_2_12 h).comp (Paper.glEquiv _ _ _).bijective

theorem checked (h : Problem.linear L ∈ D.typeA) :
    generalLinearCount? L.quaternionic L.rows = some (Nat.card L.model.U) :=
  Paper.checked_GL.mpr ⟨⟨⟨L.sorted,L.positive⟩,L.even⟩,
    Nat.card_congr (Equiv.ofBijective _ (assignments_bijective h))⟩

end Linear

namespace Unitary
variable {xs : DualPart} {hs : xs.SortedGE} {cv : Bool} {pq : Signs}
  {P : Unitary hs cv pq} (h : Problem.unitary P ∈ D.typeA)

include h

omit hVogan in
theorem checked : unitaryCount? cv xs pq = some (Nat.card P.model.U) := by
  rw [unitaryCount?_valid ⟨⟨hs,P.positive⟩,P.size⟩,count_eq h]

omit hVogan in
theorem assignments :
    Nat.card P.model.U = Nat.card (Paper.PAPMixed cv xs hs pq) := by
  obtain ⟨_,he⟩ := Paper.checked_U.mp (checked h)
  exact he.symm

omit hVogan in
theorem chains : (TypeA.Tower.traces cv xs pq).toFinset.card = Nat.card P.model.U :=
  (TypeA.Tower.traces_card cv xs pq).trans (count_eq h).symm

omit hVogan in
theorem signature_support :
    Nonempty P.model.U ↔ Paired xs (required cv xs) ∧
      (halfOther xs (required cv xs)).sum + DualPart.Iteration.evenRowSum (parityRows xs (required cv xs)) ≤
      min pq.1 pq.2 := by
  have hc := unitaryCount_positive_iff hs cv pq
  rw [← count_eq h,Nat.card_pos_iff,and_iff_left (inferInstance : Finite P.model.U)] at hc
  simpa [P.size] using hc

end Unitary
end A

end BMSZ.Theory
