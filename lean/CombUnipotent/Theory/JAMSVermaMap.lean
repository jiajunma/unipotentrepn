import CombUnipotent.Theory.JAMSVermaPresentation
import CombUnipotent.Theory.JAMSCyclicDescent

/-! # The full Verma ideal in both models, with properness and uniqueness -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Symmetric.Marked.Cartan Module

theorem linear_verma_map {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (B : Basis (Fin n) ℂ V) {l : List ℤ} (hl : l.length = n) (x : Family.linear.U n) :
    x ∈ Family.linear.verma n l ↔ linearModel B x ∈ (roots B (Equiv.refl _)).relations
      (flagWeight B l) := by
  rw [matrix_verma_span, flag_relations]
  exact span_transport (linearModel B) (matrixRelations n l)
    (Set.range (flagGenerator B l)) (fun a => linear_relation_iff B hl a) x

theorem linear_verma_proper {n : ℕ} {l : List ℤ} (hl : l.length = n) :
    Family.linear.verma n l ≠ ⊤ := by
  let B := Pi.basisFun ℂ (Fin n)
  have hp : Submodule.span (endData (Fin n → ℂ)).U (Set.range (flagGenerator B l)) ≠ ⊤ := by
    rw [← flag_relations]
    exact flag_proper B l
  rw [matrix_verma_span]
  exact proper_transport (linearModel B) _ _
    (span_transport (linearModel B) (matrixRelations n l)
      (Set.range (flagGenerator B l)) (linear_relation_iff B hl)) hp

theorem linear_character_unique {n : ℕ} {l : List ℤ} (hl : l.length = n) :
    ∃! χ : Subalgebra.center ℂ (Family.linear.U n) →ₐ[ℂ] ℂ, onGenerator (Family.linear.verma n
      l) χ := by
  let b := Pi.basisFun ℂ (Fin n)
  refine onGenerator_exists_unique (linearModel b) (Family.linear.verma n l)
    ((roots b (Equiv.refl _)).relations (flagWeight b l)) ?_
    (flag_character_unique b l)
  intro x
  rw [matrix_verma_span, flag_relations]
  exact span_transport (linearModel b) (matrixRelations n l)
    (Set.range (flagGenerator b l)) (linear_relation_iff b hl) x

end BMSZ.Theory.Paper.JAMS.Family
