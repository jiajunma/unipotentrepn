import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Noetherian.Basic

/-! # Two parameters on a module and the correction at the origin
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

universe v

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M]

/-- The quotient of the upper space by its intersection with the lower space. -/
abbrev layer (U V : Submodule R M) := V ⧸ U.comap V.subtype

/-- Preimage in the original module of the torsion in the first fibre.
The parameter acting on that fibre is written first. -/
def saturation (f : End R M) (I : Submodule R M) : Submodule R M :=
  ⨆ n : ℕ, I.comap (f ^ n)

/-- First reduce modulo `t`, then discard `s`-torsion before reducing modulo `s`. -/
def denominator (s t : End R M) : Submodule R M :=
  s.range ⊔ saturation s t.range

/-- Intervals inside either the common unsaturated fibre or the common
intersection term. Neither one is required to have the final support. -/
def atOrigin (s t : End R M) (U V : Submodule R M) : Prop :=
  U ≤ V ∧ (s.range ⊔ t.range ≤ U ∨ (s * t).range ≤ U ∧ V ≤ s.range ⊓ t.range)

/-- The universal test for equality of exact-sequence classes, restricted to
the two modules used by the argument. The ring can contain both enveloping
algebra operators and all compact-group operators. -/
def additiveOn (s t : End R M) {G : Type v} [AddCommGroup G]
    (c : Submodule R M → Submodule R M → G) : Prop :=
  (∀ U V W, atOrigin s t U W → U ≤ V → V ≤ W → c U W = c U V + c V W) ∧
  (∀ U V U' V', atOrigin s t U V → atOrigin s t U' V' →
    Nonempty (layer U V ≃ₗ[R] layer U' V') → c U V = c U' V')

/-- S3 of the specialization argument for JAMS (9.38). Neither parameter
has to be injective after reducing by the other. The two individual
injections hold on the original module. -/
def IteratedSpecialization (R M : Type) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  IsNoetherian R M → ∀ s t : End R M, Commute s t → Function.Injective s →
    Function.Injective t → ∀ (G : Type v) [AddCommGroup G]
    (c : Submodule R M → Submodule R M → G), additiveOn s t c →
    c (denominator s t) ⊤ =
      c (s.range ⊔ t.range) ⊤ - c (s * t).range (s.range ⊓ t.range) ∧
    c (denominator s t) ⊤ = c (denominator t s) ⊤

end BMSZ.AC.Rees
