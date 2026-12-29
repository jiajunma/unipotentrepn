import CombUnipotent.Symmetric.MarkedRealEquationTests
import CombUnipotent.Symmetric.MarkedRealEquationTerms
import CombUnipotent.Symmetric.MarkedScalarLieForms

/-! # A scalar test for the real and quaternionic commutants -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV Standard Orbit
open scoped ComplexConjugate

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : SmoothGroup} (X : A.lie) {V : Type} [AddCommGroup V] [Module ℂ V]
  (g : A.G →* V ≃ₗ[ℂ] V) (T : End ℂ V)
  (h : ∀ v (L : Dual ℂ V), A.Differential X (fun a ↦ L (g a v)) (L (T v)))

include h in
theorem differential_semilinear (J : V →ₗ⋆[ℂ] V)
    (hj : ∀ a v, J (g a v) = g a (J v)) : Intertwines J J T := by
  intro v
  apply vector_dual_eq
  intro L
  obtain ⟨P, hP⟩ := semilinear_conjugate_dual J L
  exact differential_conjugate_equation X g T h (complex_differential_conj X) J hj v L P hP

include h in
theorem linear_differential_mem {q : Bool} (Y : LinearData q V)
    (hg : ∀ a, g a ∈ Y.group) :
    T ∈ linearLie Y :=
  (mem_linearLie Y T).mpr
    (differential_semilinear X g T h Y.J (centralizer_equation g Y hg))

end BMSZ.Counting.Symmetric.Marked.Cartan
