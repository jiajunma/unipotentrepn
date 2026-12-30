import CombUnipotent.AC.ReesFirstSpace
import CombUnipotent.AC.ReesFiniteSpan
import CombUnipotent.AC.ReesOrderEvaluation
import CombUnipotent.AC.OrbitPointAction

/-! # Finite generation over the remaining coordinates and scalar
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Orbit
open scoped Classical

variable {A M : Type} [Ring A] [AddCommGroup M] [Module A M]
    (p q : End A M) (h : Commute p q)
variable (k : Type) [Field k] [Algebra k A]
variable {B E : Type} [CommRing B] [Algebra k B] [AddCommGroup E] [Module k E]
    (a b : A) (D : E →ₗ[k] A)

/-- It suffices to produce one polynomial representative for each
operator generator on the first axis. -/
theorem first_finite [Module.Finite (lieAlgebraPart a b D) M]
    (ι : B →ₐ[k] firstAlgebra p q h)
    (ha : firstMap p q h k a ∈ Set.range ι) (hb : firstMap p q h k b ∈ Set.range ι)
    (hd : ∀ e, firstMap p q h k (D e) ∈ Set.range ι) :
    finiteOver ι (firstSpace p q h k) := by
  have hh : lieAlgebraPart a b D ≤ ι.range.comap (firstMap p q h k) := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨e,rfl⟩)
    · rcases hx with rfl|h'
      · exact ha
      rw [show x = b from h']
      exact hb
    exact hd e
  letI := Module.compHom (firstSpace p q h k) ι.toRingHom
  change Module.Finite B (firstSpace p q h k)
  apply finite_from_span (R := lieAlgebraPart a b D)
    (firstLift p q h k) (first_lift_onto p q h k)
  intro r
  obtain ⟨d,he⟩ := hh r.prop
  refine ⟨d,fun x ↦ ?_⟩
  change firstLift p q h k (r.val • x) = ι d • firstLift p q h k x
  change ι d = firstMap p q h k r.val at he
  rw [first_lift_smul,he]

end BMSZ.AC.Rees
