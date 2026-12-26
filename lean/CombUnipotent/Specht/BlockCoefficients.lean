import CombUnipotent.Specht.LeftStrip

/-! # Pieri recurrence for multiplicities with an arbitrary auxiliary inducing character -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm Roots OAI.Saxl
variable {K G : Type} [Fintype K] [Group G] [Finite G]
  (φ : G →* SignedPerm K) (χ : G →* ℂ) {a b z n : ℕ} (col : Bool)

omit [Fintype K] in
theorem appended_mean {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (side : Bool) (ρ : Representation ℂ (SignedPerm (K ⊕ Fin z)) V) :
    (inducedMultiplicity (join φ (MonoidHom.id (SignedPerm (Fin z))))
      (pairChar χ (factor col side)) ρ : ℂ) =
      mean (fun x ↦ mean (fun y ↦ ρ.character (blocks (φ x,y)) * factor col side y) *
        χ x⁻¹) := by
  rw [mean_mult,mean_prod]
  refine congrArg mean (funext fun x ↦ ?_)
  rw [← mean_right]
  refine congrArg mean (funext fun y ↦ ?_)
  change ρ.character (blocks (φ x,y)) * (χ x⁻¹ * factor col side y⁻¹) = _
  rw [factor_inv,mul_comm (χ _),mul_assoc]

theorem right_rule (e : Fin a ⊕ Fin b ≃ K) (d : Fin b ⊕ Fin z ≃ Fin n)
    (f : Fin a ⊕ Fin n ≃ K ⊕ Fin z) (p : Nat.Partition a) (q : Nat.Partition n) :
    inducedMultiplicity (join φ (MonoidHom.id (SignedPerm (Fin z))))
      (pairChar χ (factor col true)) (label f p q) =
      ∑ u : Nat.Partition b, strip col (partitionDiagram u) (partitionDiagram q) *
        inducedMultiplicity φ χ (label e p u) := by
  apply Nat.cast_injective (R := ℂ)
  rw [appended_mean,Nat.cast_sum]
  simp only [right_strip e d,sum_mul,mean_sum,mul_assoc,mean_mul,Nat.cast_mul,mean_mult]

theorem left_rule (e : Fin a ⊕ Fin b ≃ K) (d : Fin a ⊕ Fin z ≃ Fin n)
    (f : Fin n ⊕ Fin b ≃ K ⊕ Fin z) (p : Nat.Partition n) (q : Nat.Partition b) :
    inducedMultiplicity (join φ (MonoidHom.id (SignedPerm (Fin z))))
      (pairChar χ (factor col false)) (label f p q) =
      ∑ u : Nat.Partition a, strip col (partitionDiagram u) (partitionDiagram p) *
        inducedMultiplicity φ χ (label e u q) := by
  apply Nat.cast_injective (R := ℂ)
  rw [appended_mean,Nat.cast_sum]
  simp only [left_strip e d,sum_mul,mean_sum,mul_assoc,mean_mul,Nat.cast_mul,mean_mult]

theorem short_rule (side : Bool) (f : Fin a ⊕ Fin b ≃ K ⊕ Fin z)
    (p : Nat.Partition a) (q : Nat.Partition b) (h : (if side then b else a) < z) :
    inducedMultiplicity (join φ (MonoidHom.id (SignedPerm (Fin z))))
      (pairChar χ (factor col side)) (label f p q) = 0 := by
  apply Nat.cast_injective (R := ℂ)
  rw [appended_mean]
  have he (g : SignedPerm K) :
      mean (fun y ↦ (label f p q).character (blocks (g,y)) * factor col side y) = 0 := by
    cases side
    · exact left_short col p q g f h
    · exact extra_short col p q g f h
  simp only [he,zero_mul,mean_const,Nat.cast_zero]

end BMSZ.Counting.Wreath
