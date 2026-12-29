import CombUnipotent.AC.Module

/-! # Equivariant arrows for the complex compact and Lie algebra actions -/

noncomputable section
namespace BMSZ.AC.HC
open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open ClassicalSpace ClassicalSpace.PolarOrbit

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] {M : HC s X} {N : HC s Y} {R : HC s Z}

/-- Morphisms of the algebraic pair, prior to any choice of filtration. -/
structure Respects (M : HC s X) (N : HC s Y) (f : X →ₗ[ℂ] Y) : Prop where
  compact : ∀ g x, f (M.K g x) = N.K g (f x)
  lie : ∀ a x, f (M.D a x) = N.D a (f x)

structure Sequence (M : HC s X) (N : HC s Y) (R : HC s Z) where
  j : X →ₗ[ℂ] Y
  p : Y →ₗ[ℂ] Z
  left : Respects M N j
  right : Respects N R p
  inj : Function.Injective j
  onto : Function.Surjective p
  exact : j.range = p.ker

variable {f : X →ₗ[ℂ] Y} (h : Respects M N f)

include h

theorem Respects.map {U : Submodule ℂ X} (hu : M.Invariant U) : N.Invariant (U.map f) := by
  constructor
  · rintro g _ ⟨x,hx,rfl⟩
    exact ⟨_,hu.1 g x hx,h.compact g x⟩
  · rintro a _ ⟨x,hx,rfl⟩
    exact ⟨_,hu.2 a x hx,h.lie a x⟩

theorem Respects.comap {U : Submodule ℂ Y} (hu : N.Invariant U) :
    M.Invariant (U.comap f) := by
  constructor
  · intro g x hx
    change f (M.K g x) ∈ U
    rw [h.compact]
    exact hu.1 g _ hx
  · intro a x hx
    change f (M.D a x) ∈ U
    rw [h.lie]
    exact hu.2 a _ hx

theorem Respects.ker : M.Invariant f.ker :=
  h.comap (U := ⊥) (by
    constructor <;> intro g x hx <;> simp only [Submodule.mem_bot] at hx ⊢ <;> rw [hx,map_zero])

theorem Respects.range : N.Invariant f.range := by
  rw [← Submodule.map_top]
  exact h.map ⟨fun _ _ _ ↦ trivial,fun _ _ _ ↦ trivial⟩

end BMSZ.AC.HC
