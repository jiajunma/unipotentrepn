import CombUnipotent.Cartans.BReindex

/-! # Transport of the actual orbit term by a change of frame -/

noncomputable section

namespace BMSZ.Counting.CartanB
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical

open Cartans Representation

namespace Frame

variable {T A S R I J B G U V : Type} {s r : ℕ}

def Returns {e : B ⊕ G ≃ Axes T A S R} (v : Frame e) (w : IntegralWeyl B G)
    (g : RealWeyl T A S R) : Prop :=
  g • v.data = v.data ∧ realIncl g * v.chart = v.chart * block e w

theorem returns_iff {e : B ⊕ G ≃ Axes T A S R} (v : Frame e) (w : IntegralWeyl B G) :
    w ∈ v.Stab ↔ ∃ g, v.Returns w g := v.fixes_iff w

theorem return_unique {e : B ⊕ G ≃ Axes T A S R} (v : Frame e) (w : v.Stab)
    (g : RealWeyl T A S R) (h : v.Returns w.val g) : g = v.conjugate w := by
  apply realIncl_injective
  rw [conjugate_eq]
  exact eq_mul_inv_of_mul_eq h.2

theorem returns_conjugate {e : B ⊕ G ≃ Axes T A S R} (v : Frame e) (w : v.Stab) :
    v.Returns w.val (v.conjugate w) := by
  obtain ⟨g,hg⟩ := (v.returns_iff _).mp w.property
  rw [← v.return_unique w g hg]
  exact hg

variable {e : B ⊕ G ≃ Axes T A (Fin s) (Fin r)}
  {f : U ⊕ V ≃ Axes I J (Fin s) (Fin r)}

/-- The change on the real side need only transport returning elements
and preserve the imaginary direction product. -/
structure Comparison [Fintype T] [Fintype I] (v : Frame e) (z : Frame f)
    (ρ : IntegralWeyl B G ≃* IntegralWeyl U V) where
  normal : RealWeyl T A (Fin s) (Fin r) → RealWeyl I J (Fin s) (Fin r)
  onto : Function.Surjective normal
  shift : IntegralWeyl U V
  square (w : IntegralWeyl B G) (g : RealWeyl T A (Fin s) (Fin r)) :
    v.Returns w g ↔ z.Returns (shift * ρ w * shift⁻¹) (normal g)
  sign (g : RealWeyl T A (Fin s) (Fin r)) : imaginary (normal g) = imaginary g

namespace Comparison

variable [Fintype T] [Fintype I] {v : Frame e} {z : Frame f}
  {ρ : IntegralWeyl B G ≃* IntegralWeyl U V} (D : Comparison v z ρ)

def small : v.Stab ≃ z.Stab :=
  Equiv.subtypeEquiv (ρ.toEquiv.trans (MulAut.conj D.shift).toEquiv) fun w ↦ by
    rw [returns_iff,returns_iff]
    constructor
    · rintro ⟨g,hg⟩
      exact ⟨D.normal g,(D.square w g).mp hg⟩
    · rintro ⟨y,hy⟩
      obtain ⟨g,rfl⟩ := D.onto y
      exact ⟨g,(D.square w g).mpr hy⟩

theorem small_sign (w : v.Stab) :
    imaginary (z.conjugate (D.small w)) = imaginary (v.conjugate w) := by
  rw [← z.return_unique (D.small w) (D.normal (v.conjugate w))
    ((D.square _ _).mp (v.returns_conjugate w)),D.sign]

variable [Fintype B] [Fintype G] [Fintype U] [Fintype V]

include D in
theorem character (w : IntegralWeyl B G) :
    v.orbitLine.induced.character w = z.orbitLine.induced.character (ρ w) := by
  have ht : (ind (ρ.toMonoidHom.comp v.orbitLine.incl) (characterLine v.orbitLine.sign)).character =
      z.orbitLine.induced.character := by
    refine CrossAction.transport _ _ _ _ D.small D.shift ?_ ?_
    · intro x
      change D.shift * ρ x.val * D.shift⁻¹ * D.shift = D.shift * ρ x.val
      rw [inv_mul_cancel_right]
    · intro x
      rw [line_char,line_char]
      exact D.small_sign x
  rw [← CrossAction.trans,CrossAction.along_iso ρ] at ht
  rw [← ht]
  change _ = v.orbitLine.induced.character (ρ.symm (ρ w))
  rw [MulEquiv.symm_apply_apply]

end Comparison

end Frame

end BMSZ.Counting.CartanB
