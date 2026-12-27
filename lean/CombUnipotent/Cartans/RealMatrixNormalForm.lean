import CombUnipotent.Cartans.RealMatrixMap
import CombUnipotent.Cartans.RealMatrixPhase

/-! # Orthogonal normal forms for an arbitrary paired family -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Change.Parts
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum Lines FormData
variable {I : Type} [LinearOrder I] {D : FormData I} (P : Parts D)

abbrev model := RealMatrix.paired P.t P.s P.r (Fin P.a)

def normalize (h : ∀ i, D.partner i ≠ i) : Coordinates D P.model where
  index := P.bijection h
  real := P.index_real
  partner := P.index_partner
  c := P.scalar
  gram := P.gram
  real_coeff := P.conjugation

def residual (D : FormData I) (i : I) : Bool := decide (D.sign i = 1)

omit [LinearOrder I] in
theorem residual_sign (i : I) :
    (if residual D i then (1 : ℂ) else -1) = D.b i * D.j i := by
  change (if residual D i then (1 : ℂ) else -1) = D.sign i
  rcases mul_self_eq_one_iff.mp (D.sign_sq i) with h|h <;> norm_num [residual,h]

variable {i₀ : I} (h₀ : D.partner i₀ = i₀) (hu : ∀ i, D.partner i = i → i = i₀)

abbrev extra (i₀ : I) := RealMatrix.odd P.t P.s P.r (Fin P.a) (residual D i₀)

def normalizeOdd (h₀ : D.partner i₀ = i₀) (hu : ∀ i, D.partner i = i → i = i₀) :
    Coordinates D (P.extra i₀) where
  index := P.augmentedBijection h₀ hu
  real := by
    rintro (x|u)
    · exact P.index_real x
    · exact (residual_real h₀ hu).symm
  partner := by
    rintro (x|u)
    · exact P.index_partner x
    · exact h₀.symm
  c := Sum.elim P.scalar (fun _ ↦ phase (D.j i₀))
  gram := by
    rintro (x|u)
    · exact P.gram x
    · change (if residual D i₀ then 1 else -1) * phase (D.j i₀) * phase (D.j i₀) = D.b i₀
      rw [residual_sign,mul_assoc,phase_sq (D.j_sq _),mul_assoc,D.j_sq,mul_one]
  real_coeff := by
    rintro (x|u)
    · exact P.conjugation x
    · exact (one_mul _).trans (phase_conj (D.j_sq _))

variable [Fintype I]

include P in
theorem standard_even (h : ∀ i, D.partner i ≠ i) :
    conjugate D P.model (spectrum D) (torus P.t P.s P.r (Fin P.a)) ∧
      D.space.gradingSignature = (2*P.t+P.a+2*P.r, 2*P.t+P.a+2*P.s) := by
  let c := P.normalize h
  refine ⟨?_,?_⟩
  · rw [← spectrum_even]
    exact c.isometry
  · rw [c.signature,model,paired_signature,Fintype.card_fin]

include h₀ hu in
theorem standard_odd :
    conjugate D (P.extra i₀) (spectrum D) (augmented P.t P.s P.r (Fin P.a)) ∧
      D.space.gradingSignature =
        (2*P.t+P.a+2*P.r + (if residual D i₀ then 1 else 0),
         2*P.t+P.a+2*P.s + (if residual D i₀ then 0 else 1)) := by
  let c := P.normalizeOdd h₀ hu
  refine ⟨?_,?_⟩
  · rw [← spectrum_odd _ _ _ _ (residual D i₀)]
    exact c.isometry
  · rw [c.signature,extra,odd_signature,Fintype.card_fin]

end BMSZ.Counting.RealMatrix.Change.Parts
