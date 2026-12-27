import CombUnipotent.Cartans.RealMatrixDiagonalLie
import CombUnipotent.Cartans.RealMatrixInfinitesimal

/-! # Every orthogonal block shape occurs as a full-rank Cartan centralizer -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End FormData Change RealTorus Lines Sum
variable {t s r : ℕ} {A : Type}

section
variable (t s r : ℕ) (A : Type) [Fintype A]

theorem even_rank :
    finrank ℂ (Vec (LinesOf t s r A)) / 2 = finrank ℝ (Tangent t s r A) := by
  rw [finrank_pi,paired_card,tangent_rank]
  omega

theorem odd_rank :
    finrank ℂ (Vec (LinesOf t s r A ⊕ Unit)) / 2 = finrank ℝ (Tangent t s r A) := by
  rw [finrank_pi,Fintype.card_sum,paired_card,Fintype.card_unit,tangent_rank]
  omega

attribute [local instance] oddDecidable
variable [DecidableEq A]

theorem even_centralizer (g : Vec (LinesOf t s r A) ≃ₗ[ℂ] Vec (LinesOf t s r A)) :
    g ∈ centralizer (paired t s r A).space (Set.range (evenData t s r A).op) ↔
      ∃ z ∈ torus t s r A, ∀ x, g x = scales z x :=
  (evenData t s r A).member (even_rank t s r A).le (maximal_even _ _ _ _) g

theorem odd_centralizer (u : Bool)
    (g : Vec (LinesOf t s r A ⊕ Unit) ≃ₗ[ℂ] Vec (LinesOf t s r A ⊕ Unit)) :
    g ∈ centralizer (odd t s r A u).space (Set.range (oddData t s r A u).op) ↔
      ∃ z ∈ augmented t s r A, ∀ x, g x = scales z x :=
  (oddData t s r A u).member (odd_rank t s r A).le (maximal_odd _ _ _ _ _) g
end

variable {p q : ℕ}

def shapeD (x : CartanD.Shape p q) :=
  evenData x.pairs x.s x.r (Fin x.split)

def shapeB (x : CartanB.Cartan p q) :=
  oddData x.t (CartanB.compact p q x).s (CartanB.compact p q x).r (Fin x.a)
    (CartanB.Langlands.positive x)

theorem realize_D (x : CartanD.Shape p q) :
    TypeD (centralizer (EvenCartan.standard x).space (Set.range (shapeD x).op))
      (EvenCartan.standard x).space x :=
  (shapeD x).realization (even_rank _ _ _ _).le (maximal_even _ _ _ _)

theorem realize_B (x : CartanB.Cartan p q) :
    TypeB (centralizer (CartanB.Langlands.standard x).space (Set.range (shapeB x).op))
      (CartanB.Langlands.standard x).space x :=
  (shapeB x).realization (odd_rank _ _ _ _).le (maximal_odd _ _ _ _ _)

end BMSZ.Counting.RealMatrix.Regular
