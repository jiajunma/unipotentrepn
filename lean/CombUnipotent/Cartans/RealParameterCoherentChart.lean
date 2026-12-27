import CombUnipotent.Cartans.RealParameterCopies
import CombUnipotent.Cartans.RealParameterNatural

/-! # Applying a coefficient homomorphism to coherent families -/

noncomputable section

namespace BMSZ.Counting.Continuation.Wall
open BMSZ.Theory.Annihilator
open scoped Classical Pointwise

open Module Representation

variable {G I K T V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {τ : Representation ℂ G W}
  {b : Basis I ℂ V} {c : Basis K ℂ W}

open RealTorus.Coherent (Coset)
variable {L : Type} [AddCommGroup L] {A : Coset G L}

/-- A realization of the given representation by the translation equations (3.1). -/
structure Chart (A : Coset G L) (ρ : Representation ℂ G V) where
  U : Type
  [add : AddCommGroup U]
  [module : Module ℂ U]
  equations : RealTorus.Coherent.System L U
  stable : equations.Invariant A
  equiv : ρ.Equiv (RealTorus.Coherent.System.continuation stable)

attribute [instance] Chart.add Chart.module

namespace Chart

variable (P : Chart A ρ) (Q : Chart A τ)

def value (μ : L) : V →ₗ[ℂ] P.U :=
  (P.equations.block μ).subtype ∘ₗ P.equations.evaluation μ ∘ₗ P.equiv.toLinearEquiv.toLinearMap

theorem point (μ : L) (x : V) : P.value μ x = (P.equiv x).val μ := rfl

theorem injective {μ : L} (h : Function.Injective (P.equations.evaluation μ)) :
    Function.Injective (P.value μ) :=
  Subtype.val_injective.comp (h.comp P.equiv.toLinearEquiv.injective)

theorem ext {x y : V} (h : ∀ μ, P.value μ x = P.value μ y) : x = y :=
  P.equiv.toLinearEquiv.injective (Subtype.ext (funext h))

def lift (f : P.equations.Morphism Q.equations) : ρ.IntertwiningMap τ :=
  Q.equiv.symm.toIntertwiningMap.comp
    ((f.intertwiner P.stable Q.stable).comp P.equiv.toIntertwiningMap)

theorem lift_value (f : P.equations.Morphism Q.equations) (μ : L) (x : V) :
    Q.value μ (P.lift Q f x) = f.map (P.value μ x) := by
  rw [Q.point,P.point]
  change (Q.equiv (Q.equiv.symm (f.intertwiner P.stable Q.stable (P.equiv x)))).val μ = _
  rw [Q.equiv.apply_symm_apply]
  rfl

/-- The fixed point identity for a weight stabilizer is automatic. -/
theorem fixed (g : G) (μ : L) (h : A.act g⁻¹ μ = μ) :
    P.value μ ∘ₗ ρ g = P.value μ := by
  ext x
  rw [LinearMap.comp_apply,P.point,P.point]
  change (P.equiv.toIntertwiningMap (ρ g x)).val μ = _
  rw [P.equiv.toIntertwiningMap.isIntertwining,RealTorus.Coherent.System.continuation_apply,h]
  rfl

end Chart

end BMSZ.Counting.Continuation.Wall
