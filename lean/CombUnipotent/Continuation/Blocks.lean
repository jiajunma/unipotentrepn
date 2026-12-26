import CombUnipotent.Continuation.Evaluation

/-! # Traces and multiplicities of the cell subquotients -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]

variable {C : Type} [Fintype C] {ρ : Representation ℂ G V}
  {Q : C → FDRep ℂ G}

/-- Coordinates on successive subquotients. Only the entries inside a
cell are prescribed. The action on the original basis may mix cells. -/
structure ByCells (ρ : Representation ℂ G V) (Q : C → FDRep ℂ G) where
  I : C → Type
  [finite (c : C) : Fintype (I c)]
  basal : Basis (Σ c, I c) ℂ V
  localBasis (c : C) : Basis (I c) ℂ (Q c).V
  entry (g : G) (c : C) (i j : I c) :
    basal.repr (ρ g (basal ⟨c,j⟩)) ⟨c,i⟩ =
      (localBasis c).repr (realize (Q c) g (localBasis c j)) i

attribute [instance] ByCells.finite

theorem trace_on_basis {I : Type} [Fintype I]
    (ρ : Representation ℂ G V) (b : Basis I ℂ V) (g : G) :
    ρ.character g = ∑ i, b.repr (ρ g (b i)) i := by
  change LinearMap.trace ℂ V (ρ g) = _
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply]

theorem ByCells.trace (D : ByCells ρ Q) (g : G) :
    ρ.character g = ∑ c, (realize (Q c)).character g := by
  rw [trace_on_basis ρ D.basal, Fintype.sum_sigma]
  exact sum_congr rfl fun c _ ↦ by
    rw [trace_on_basis _ (D.localBasis c)]
    exact sum_congr rfl fun j _ ↦ D.entry g c j j

variable [Finite G] [FiniteDimensional ℂ V] {L : Type} [Fintype L]

theorem ByCells.mult (D : ByCells ρ Q) (S : Resolution G L) (l : L) :
    S.mult ρ l = ∑ c, S.mult (realize (Q c)) l := by
  apply Nat.cast_injective (R := ℂ)
  simp only [Resolution.mult, Nat.cast_sum, mean_hom, D.trace, sum_mul, mean_sum]

end BMSZ.Counting.Continuation
