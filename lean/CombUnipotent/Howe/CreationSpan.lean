import CombUnipotent.Howe.InvariantSymbols
import CombUnipotent.Howe.Mixed

/-!
# The pure quadratics of a classical dual pair

On either eigenphase of the complexified Howe space, the restrictions
of the compact invariant quadratics are exactly the infinitesimal
quadratic symbols of the opposite noncompact summand.
-/

noncomputable section
namespace BMSZ.Howe
open Module ClassicalSpace

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {C : ClassicalSpace V} {D : ClassicalSpace W}
  (hd : C.IsHoweDual D) {z : ℂ} (hz : z * z = -1) {q : (V →ₗ[ℂ] W) → ℂ}

include hd hz

theorem pure_post (hq : q ∈ invariant (C.preHowe W) 2) :
    ∃ X ∈ D.p, ∀ f, C.homL D f = z • f → q f = C.postSymbol D f X := by
  obtain ⟨T, hT, he, _⟩ := quadratic_map (C.howeSpace D hd) (pre_preserves C D hd) hq
  obtain ⟨A, ha⟩ := rectangular_pre hT hd z
  obtain ⟨X, hx, hu⟩ := D.noncompact_representative A
  refine ⟨X, hx, fun f hf ↦ ?_⟩
  rw [hu (C.postSymbol D f) (C.postSymbol_adjoint D hd f A) (C.postSymbol_k D hz hf),
    he, ha f hf]
  rfl

theorem pure_pre (hq : q ∈ invariant (D.postHowe V) 2) :
    ∃ X ∈ C.p, ∀ f, C.homL D f = z • f → q f = C.preSymbol D f X := by
  obtain ⟨T, hT, he, _⟩ := quadratic_map (C.howeSpace D hd) (post_preserves C D hd) hq
  obtain ⟨B, hb⟩ := rectangular_post hT hd z
  obtain ⟨X, hx, hu⟩ := C.noncompact_representative B
  refine ⟨X, hx, fun f hf ↦ ?_⟩
  rw [hu (C.preSymbol D f) (C.preSymbol_adjoint D hd f B) (C.preSymbol_k D hz hf),
    he, hb f hf]
  rfl

theorem creation_span :
    ((∃ p ∈ invariant (C.preHowe W) 2, ∀ f, C.homL D f = z • f → q f = p f) ↔
      ∃ A ∈ D.p, ∀ f, C.homL D f = z • f → q f = C.postSymbol D f A) ∧
    ((∃ p ∈ invariant (D.postHowe V) 2, ∀ f, C.homL D f = z • f → q f = p f) ↔
      ∃ A ∈ C.p, ∀ f, C.homL D f = z • f → q f = C.preSymbol D f A) := by
  constructor
  · constructor
    · rintro ⟨p, hp, he⟩
      obtain ⟨A, ha, r⟩ := pure_post hd hz hp
      exact ⟨A, ha, fun f hf ↦ (he f hf).trans (r f hf)⟩
    rintro ⟨A, _, h⟩
    exact ⟨_, postSymbol_mem C D hd A, h⟩
  constructor
  · rintro ⟨p, hp, he⟩
    obtain ⟨A, ha, r⟩ := pure_pre hd hz hp
    exact ⟨A, ha, fun f hf ↦ (he f hf).trans (r f hf)⟩
  rintro ⟨A, _, h⟩
  exact ⟨_, preSymbol_mem C D hd A, h⟩

end BMSZ.Howe
