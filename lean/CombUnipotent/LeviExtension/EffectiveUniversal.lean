import CombUnipotent.LeviExtension.EffectiveScalar
import CombUnipotent.Analysis.IntegralGradedSymbol

/-! # The tautological matrix with all ambient linear coordinates -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

open Analysis.SectionTen.Moment MvPolynomial
variable {V S : Type} [AddCommGroup V] [Module ℂ V] [CommRing S] [Algebra ℂ S]

def character (y : End ℂ V) : Poly V →ₐ[ℂ] ℂ := aeval fun i ↦ i y

theorem character_apply (y : End ℂ V) (p : Poly V) : character y p = ev y p := rfl

variable [FiniteDimensional ℂ V]

def universal (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    Poly V ⊗[ℂ] End ℂ V :=
  let b := Module.finBasis ℂ (End ℂ V)
  ∑ i, X (b.coord i) ⊗ₜ[ℂ] b i

theorem universal_at (y : End ℂ V) :
    atCharacter (End ℂ V) (character y) (universal V) = y := by
  let b := Module.finBasis ℂ (End ℂ V)
  rw [universal,map_sum]
  refine Eq.trans (Finset.sum_congr rfl ?_) (b.sum_repr y)
  intro i _
  change ev y (X (b.coord i)) • b i = _
  rw [ev,eval_X,Basis.coord_apply]

theorem universal_power (l : Coordinate V) (y : End ℂ V) (n : ℕ) :
    ev y (read l (universal V ^ n)) = l (y ^ n) := by
  rw [← character_apply,read_at,map_pow,universal_at]

/-- The matrix after specialization to any scalar algebra. -/
def matrixAt (φ : Poly V →ₐ[ℂ] S) := specialize (End ℂ V) φ (universal V)

theorem matrixAt_entry (φ : Poly V →ₐ[ℂ] S)
    (h : ∀ p, (∀ x : End ℂ V, ev x p = 0) → φ p = 0) (l : Coordinate V) :
    read l (matrixAt φ) = φ (X l) := by
  rw [matrixAt,read_specialize,← sub_eq_zero,← map_sub]
  apply h
  intro x
  rw [map_sub,← character_apply,read_at,universal_at]
  simp only [ev,eval_X,sub_self]

end BMSZ.Theory.LeviExtension.Effective
