import CombUnipotent.Analysis.IntegralFibreReductive

/-! # Evaluation on one transitive orbit and stabilizer descent -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre
open Module

variable {G L E F : Type*} [Group G] [Group L]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {ρ : G →* Module.End ℂ E} {σ : L →* Module.End ℂ F}

/-- The algebraic-section realization for the orbit with stabilizer L.
The function attached to x is g ↦ eval (ρ(g)x), fixing the left-covariance
convention.  The regularity test is scalar-valued. -/
structure Sections (ρ : G →* Module.End ℂ E) (σ : L →* Module.End ℂ F)
    (ev : E →ₗ[ℂ] F) where
  incl : L →* G
  regular : Set (G → ℂ)
  constants : ∀ z, (fun _ ↦ z) ∈ regular
  covariant : ∀ l x, ev (ρ (incl l) x) = σ l (ev x)
  faithful : ∀ x y, (∀ g, ev (ρ g x) = ev (ρ g y)) → x = y
  induced : ∀ f : G → F, (∀ d : Dual ℂ F, (fun g ↦ d (f g)) ∈ regular) →
    (∀ l g, f (incl l * g) = σ l (f g)) → ∃ x, ∀ g, ev (ρ g x) = f g

namespace Sections

variable {ev : E →ₗ[ℂ] F} (s : Sections ρ σ ev)

def evaluate (s : Sections ρ σ ev) : fixed ρ →ₗ[ℂ] fixed σ :=
  (ev.comp (fixed ρ).subtype).codRestrict (fixed σ) (by
    intro x l
    change σ l (ev x.val) = ev x.val
    rw [← s.covariant,show ρ (s.incl l) x.val = x.val from x.prop _])

theorem injective : Function.Injective s.evaluate := by
  intro x y h
  apply Subtype.ext
  apply s.faithful
  intro g
  rw [show ρ g x.val = x.val from x.prop _,show ρ g y.val = y.val from y.prop _]
  exact congrArg Subtype.val h

theorem surjective : Function.Surjective s.evaluate := by
  intro y
  obtain ⟨x,hx⟩ := s.induced (fun _ ↦ y.val) (fun _ ↦ s.constants _)
    (fun l _ ↦ (y.prop l).symm)
  have hfx : x ∈ fixed ρ := by
    intro g
    apply s.faithful
    intro a
    rw [← mul_apply_eq_comp,← map_mul,hx,hx]
  refine ⟨⟨x,hfx⟩,Subtype.ext ?_⟩
  change ev x = y.val
  simpa using hx 1

def evaluateEquiv (s : Sections ρ σ ev) : fixed ρ ≃ₗ[ℂ] fixed σ :=
  LinearEquiv.ofBijective s.evaluate ⟨s.injective,s.surjective⟩

def coinv (s : Sections ρ σ ev) (h : Reductive ρ) (h' : Reductive σ) :
    (E ⧸ moving ρ) ≃ₗ[ℂ] F ⧸ moving σ :=
  h.equivalence.symm.trans (s.evaluateEquiv.trans h'.equivalence)

variable (h : Reductive ρ) (h' : Reductive σ)

theorem coinv_fixed (x : E) (hx : x ∈ fixed ρ) :
    s.coinv h h' ((moving ρ).mkQ x) = (moving σ).mkQ (ev x) := by
  change s.coinv h h' (h.equivalence ⟨x,hx⟩) = _
  rw [coinv,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rfl

/-- Check equivariance at any pair fixing the basepoint.  The source
component can be any partner of the target element. -/
theorem coinv_natural (τ : E →ₗ[ℂ] E) (ξ : F →ₗ[ℂ] F)
    (T : E ⧸ moving ρ → E ⧸ moving ρ) (X : F ⧸ moving σ → F ⧸ moving σ)
    (ht : ∀ x, T ((moving ρ).mkQ x) = (moving ρ).mkQ (τ x))
    (hx : ∀ y, X ((moving σ).mkQ y) = (moving σ).mkQ (ξ y))
    (hc : ∀ g x, τ (ρ g x) = ρ g (τ x))
    (g : G) (hp : ∀ x, ξ (ev x) = ev (τ (ρ g x))) (z : E ⧸ moving ρ) :
    s.coinv h h' (T z) = X (s.coinv h h' z) := by
  obtain ⟨x,rfl⟩ := h.equivalence.surjective z
  have hf : τ x.val ∈ fixed ρ := fun k ↦ by
    rw [← hc,show ρ k x.val = x.val from x.prop _]
  rw [Reductive.equivalence_apply,ht,s.coinv_fixed h h' _ hf,s.coinv_fixed h h' _ x.prop,
    hx,hp,show ρ g x.val = x.val from x.prop _]

end Sections

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre
