import CombUnipotent.AC.ReesDegreeKernel
import CombUnipotent.AC.ReesDegreeAction
import CombUnipotent.AC.ReesDegreeDescent
import CombUnipotent.AC.ReesDegreeSeparation
import Mathlib.Analysis.Complex.Basic

/-! # The degree requirements on the two-parameter family
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {k X Y : Type} [Field k] [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] (π : X →ₗ[k] Y) (hs : Function.Surjective π)

/-- Only the effect on the homogeneous projections will be used. -/
def raises (E : ℕ → End k X) (u : X → X) : Prop :=
  (∀ x, E 0 (u x) = 0) ∧ ∀ n x, E (n+1) (u x) = u (E n x)

include hs in
theorem graded_quotient {I : Type} (p q : X → X) (u : I → X → X) (v : I → Y → Y)
    (hp : ∀ x, π (p x) = 0) (hq : ∀ x, π (q x) = 0)
    (hk : ∀ x, π x = 0 → ∃ y z, x = p y + q z)
    (hu : ∀ i x, π (u i x) = v i (π x))
    (E : ℕ → End k X) (hd : ∀ x, ∃ n, ∑ i ∈ Finset.range n, E i x = x)
    (ha : raises E p) (hb : raises E q) (hc : ∀ i, raises E (u i)) :
    ∃ F : ℕ → End k Y, (∀ y, (∀ n, F n y = 0) → y = 0) ∧
      (∀ i y, F 0 (v i y) = 0) ∧ ∀ n i y, F (n+1) (v i y) = v i (F n y) := by
  obtain ⟨F,hF⟩ := degree_descends π hs E
    (degree_kernel π E p q hp hq hk ha.1 hb.1 ha.2 hb.2)
  exact ⟨F,degree_separates π hs E F hF hd,
    degrees_raise π hs E F hF u v hu (fun i ↦ (hc i).1) (fun n i ↦ (hc i).2 n)⟩

variable {A L : Type} [Ring A] [Algebra ℂ A] [AddCommGroup L] [Module ℂ L]

/-- The total grading on the family, distinct from the auxiliary
order in which the parameters are kept in degree zero. -/
def familyGrading (a b : A) (D : L →ₗ[ℂ] A)
    (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  letI := Module.compHom M (algebraMap ℂ A)
  ∃ E : ℕ → End ℂ M, (∀ x, ∃ n, ∑ i ∈ Finset.range n, E i x = x) ∧
    raises E (fun x ↦ a • x) ∧ raises E (fun x ↦ b • x) ∧
    ∀ l, raises E (fun x ↦ D l • x)

end BMSZ.AC.Rees
