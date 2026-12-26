import CombUnipotent.Symmetric.Inducer

/-! # Pieri for an actual inducing datum extended along one block -/

noncomputable section

namespace BMSZ.Counting.Symmetric
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {a b n m z : ℕ} {P Q R : YoungDiagram}

namespace Inducer
variable (S : Inducer n)

theorem core_mult (t : ℕ) (eps : Bool) (p : Nat.Partition (2*t)) :
    (core t eps).mult p = Matching.coreDim eps (partitionDiagram p) := by
  change inducedMultiplicity (Matching.inclusion (Matching.letters t))
    (if eps then parity else 1) (spechtRep (partitionTableau p)) = _
  rw [Matching.signed_branching]
  cases eps
  · exact (Matching.core_rows _).symm
  · exact (Matching.core_cols _).symm

theorem average (col : Bool) (e : Fin n ⊕ Fin z ≃ Fin m) (p : Nat.Partition m) :
    ((S.add col e).mult p : ℂ) =
    mean (fun k ↦ mean (fun h ↦ (young p).character (permBlock e (S.incl k,h)) *
        ordinary col h) * S.χ k⁻¹) := by
  rw [mult,mean_mult]
  change mean (fun x : S.K × Perm (Fin z) ↦ (young p).character
    (permBlock e (S.incl x.1,x.2)) * (S.χ x.1⁻¹ * ordinary col x.2⁻¹)) = _
  rw [mean_prod]
  refine congrArg mean (funext fun k ↦ ?_)
  rw [← mean_right]
  refine congrArg mean (funext fun h ↦ ?_)
  rw [ordinary_inv,mul_assoc,mul_comm (ordinary col h)]

theorem step (col : Bool) (e : Fin n ⊕ Fin z ≃ Fin m) (p : Nat.Partition m) :
    (S.add col e).mult p =
      ∑ u : Nat.Partition n, S.mult u * strip col (partitionDiagram u) (partitionDiagram p) := by
  apply Nat.cast_injective (R := ℂ)
  rw [average]
  simp only [strip_average,sum_mul,mul_assoc,mean_sum,mean_mul,Nat.cast_sum,Nat.cast_mul]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [mult,mean_mult,mul_comm]

end Inducer

end BMSZ.Counting.Symmetric
