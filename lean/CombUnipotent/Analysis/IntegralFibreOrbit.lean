import CombUnipotent.Analysis.IntegralFibreEval

/-! # The equivariant fibre formula over a nonempty orbit -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre
open Module TensorProduct
open scoped Classical TensorProduct

variable {G : Type*} [Group G] {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {A M : Type*} [AddCommGroup A] [Module ℂ A] [Module (Poly V) A] [Module (Poly W) A]
  [SMulCommClass (Poly V) (Poly W) A] [SMulCommClass (Poly V) ℂ A]
  [IsScalarTower ℂ (Poly W) A]
  [AddCommGroup M] [Module (Poly V) M]
  {a : G → A → A} {u : G → M →+ M} {x : Module.End ℂ W}

variable [Module ℂ M] [IsScalarTower ℂ (Poly V) M] [IsScalarTower ℂ (Poly V) A]
  {y : Module.End ℂ V} {φ : A →ₗ[ℂ] ℂ}
  {L : Type*} [Group L] {σ : L →* Module.End ℂ (Fibre M y)}
  {ρ : G →* Module.End ℂ (tensorFibre x (Poly V) A M)}
  {h : Above φ x y}

/-- External orbit-section and reductivity inputs.  The evaluation map
is fixed on the actual moment tensor by the point over x and y. -/
structure Transitive (a : G → A → A) (u : G → M →+ M) (h : Above φ x y)
    (ρ : G →* Module.End ℂ (tensorFibre x (Poly V) A M))
    (σ : L →* Module.End ℂ (Fibre M y)) where
  pure : PureAction a u x ρ
  sections : Sections ρ σ h.evaluate
  left : Reductive ρ
  right : Reductive σ

namespace Transitive

variable (d : Transitive a u h ρ σ)

def fibreEquiv (d : Transitive a u h ρ σ) :
    Fibre (Theta (Poly V) (Poly W) a u) x ≃ₗ[ℂ] Fibre M y ⧸ moving σ :=
  (baseChange d.pure).symm.trans (d.sections.coinv d.left d.right)

theorem fixed_apply (v : tensorFibre x (Poly V) A M) (hv : v ∈ fixed ρ) :
    d.fibreEquiv (project a u x v) = (moving σ).mkQ (h.evaluate v) := by
  rw [← baseChange_mk d.pure,fibreEquiv,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  exact d.sections.coinv_fixed d.left d.right v hv

include d in
theorem fixed_surj (z : Fibre (Theta (Poly V) (Poly W) a u) x) :
    ∃ v ∈ fixed ρ, project a u x v = z := by
  obtain ⟨v,hv⟩ := ((d.left.equivalence).trans (baseChange d.pure)).surjective z
  exact ⟨v.val,v.prop,hv⟩

/-- Equivariance under a pair fixing the chosen joint point. -/
theorem equivariant
    (τ : tensorFibre x (Poly V) A M →ₗ[ℂ] tensorFibre x (Poly V) A M)
    (ξ : Fibre M y →ₗ[ℂ] Fibre M y)
    (T : Fibre (Theta (Poly V) (Poly W) a u) x → Fibre (Theta (Poly V) (Poly W) a u) x)
    (X : Fibre M y ⧸ moving σ → Fibre M y ⧸ moving σ)
    (ht : ∀ v, T (project a u x v) = project a u x (τ v))
    (hx : ∀ v, X ((moving σ).mkQ v) = (moving σ).mkQ (ξ v))
    (hc : ∀ g v, τ (ρ g v) = ρ g (τ v))
    (g : G) (hp : ∀ v, ξ (h.evaluate v) = h.evaluate (τ (ρ g v)))
    (z : Fibre (Theta (Poly V) (Poly W) a u) x) :
    d.fibreEquiv (T z) = X (d.fibreEquiv z) := by
  obtain ⟨v,hv,rfl⟩ := d.fixed_surj z
  have hv' : τ v ∈ fixed ρ := fun k ↦ by rw [← hc,hv k]
  rw [ht,d.fixed_apply _ hv',d.fixed_apply _ hv,hx,hp,hv g]

end Transitive

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre
