import CombUnipotent.Cartans.RealParameterSliceQuotient

/-! # Restriction of basal coordinates to a specified submodule -/

noncomputable section

namespace BMSZ.Counting.Continuation.Wall
open BMSZ.Theory.Annihilator
open scoped Classical Pointwise

open Module Representation

variable {G I K T V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {τ : Representation ℂ G W}
  {b : Basis I ℂ V} {c : Basis K ℂ W}

variable {J : Type} {r : J → G}

/-- Identification with the span of a subset of the given basal basis. -/
structure Selected (ρ : Representation ℂ G V) (τ : Representation ℂ G W)
    (b : Basis I ℂ V) (e : K ↪ I) where
  inc : τ.IntertwiningMap ρ
  inj : Function.Injective inc
  image : LinearMap.range inc.toLinearMap = basal b (Set.range e)

namespace Selected

variable {e : K ↪ I} (D : Selected ρ τ b e)

theorem span : LinearMap.range D.inc.toLinearMap =
    Submodule.span ℂ (Set.range (b ∘ e)) := by
  rw [D.image,basal,Set.range_comp]

def identify : W ≃ₗ[ℂ] Submodule.span ℂ (Set.range (b ∘ e)) :=
  (LinearEquiv.ofInjective D.inc.toLinearMap D.inj).trans (LinearEquiv.ofEq _ _ D.span)

theorem identify_apply (x : W) : (D.identify x).val = D.inc x := rfl

def basis : Basis K ℂ W :=
  (Basis.span (b.linearIndependent.comp e e.injective)).map D.identify.symm

theorem basis_apply (k : K) : D.inc (D.basis k) = b (e k) := by
  rw [← D.identify_apply,basis,Basis.map_apply,D.identify.apply_symm_apply,Basis.span_apply]
  rfl

theorem coord (k : K) (x : W) : D.basis.repr x k = b.repr (D.inc x) (e k) := by
  have h : D.basis.coord k = b.coord (e k) ∘ₗ D.inc.toLinearMap := by
    apply D.basis.ext
    intro l
    change D.basis.coord k (D.basis l) = b.coord (e k) (D.inc (D.basis l))
    rw [D.basis_apply,Basis.coord_apply,Basis.coord_apply,
      D.basis.repr_self_apply,b.repr_self_apply]
    simp
  exact LinearMap.congr_fun h x

theorem entry (g : G) (k l : K) :
    D.basis.repr (τ g (D.basis k)) l = b.repr (ρ g (b (e k))) (e l) := by
  rw [D.coord,D.inc.isIntertwining,D.basis_apply]

include D in
theorem stable (g : G) (x : V) (hx : x ∈ basal b (Set.range e)) :
    ρ g x ∈ basal b (Set.range e) := by
  rw [← D.image] at hx ⊢
  obtain ⟨y,rfl⟩ := hx
  exact ⟨τ g y,D.inc.isIntertwining _ _ g y⟩

end Selected

end BMSZ.Counting.Continuation.Wall
