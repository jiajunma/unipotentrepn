import CombUnipotent.Howe.GradeModel
import CombUnipotent.Howe.SlotEvaluation
import CombUnipotent.Analysis.IntegralFockInvariant

/-!
# Transporting the compact polynomial motions

A single isomorphism in each degree works for both compact actions.
The comparison uses the inverse action on the polarization so that
the matrix group acts on polynomial functions by pullback.
-/

noncomputable section
namespace BMSZ.Howe
open Module MvPolynomial Analysis.SectionTen.Moment.Fock

variable {ι E M K : Type} [Fintype ι] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup M] [Module ℂ M] {P : Split E} {β : (ι → ℂ) →ₗ[ℂ] E}
  {D : ℕ → Submodule ℂ M} {φ : Pol ι →ₗ[ℂ] M}

namespace Coordinates

variable (c : Coordinates P β)

def realization (hi : Function.Injective φ) (he : ∀ d, (Slot ι d).map φ = D d)
    (d : ℕ) : P.Grade d ≃ₗ[ℂ] D d :=
  (c.slotEquiv d).symm.trans (LinearEquiv.ofBijective
    ((φ.comp (Slot ι d).subtype).codRestrict (D d) fun p ↦ by
      rw [← he d]
      exact ⟨p.val, p.prop, rfl⟩)
    ⟨fun _ _ h ↦ Subtype.ext (hi (congrArg Subtype.val h)), fun x ↦ by
      obtain ⟨p, hp, e⟩ := (show x.val ∈ (Slot ι d).map φ from (he d).symm ▸ x.prop)
      exact ⟨⟨p, hp⟩, Subtype.ext e⟩⟩)

theorem realize_slot (hi : Function.Injective φ) (he : ∀ d, (Slot ι d).map φ = D d)
    (d : ℕ) (p : Slot ι d) : (c.realization hi he d (c.slotEquiv d p)).val = φ p.val := by
  change φ ((c.slotEquiv d).symm (c.slotEquiv d p)).val = _
  rw [LinearEquiv.symm_apply_apply]

end Coordinates

variable [Group K] [TopologicalSpace K] [TopologicalSpace M] [IsTopologicalAddGroup M]
  {H : ClassicalSpace E} {G : Set (End ℂ E)} {π : K →* (M →L[ℂ] M)}

structure CompactMotion (β : (ι → ℂ) →ₗ[ℂ] E) (φ : Pol ι →ₗ[ℂ] M)
    (G : Set (End ℂ E)) (π : K →* (M →L[ℂ] M)) where
  χ : K →* ℂ
  κ : K → End ℂ E
  onto : Set.range κ = G
  r : PolynomialMotion K ι
  acts : ∀ k p, π k (φ p) = χ k • φ (r.op k p)
  q : K → End ℂ (ι → ℂ)
  substitute : ∀ k z p, eval z (r.op k p) = eval (q k z) p
  chart_eq : ∀ k z, β (q k z) = κ k (β z)

namespace CompactMotion

variable (a : CompactMotion β φ G π) (c : Coordinates P β) (s : P.Symmetry H G)

theorem mem (k) : a.κ k ∈ G := a.onto.le (Set.mem_range_self k)

theorem on_slot (k : K) (d : ℕ) (p : Slot ι d) :
    s.pull (a.κ k) (a.mem k) d (c.slotEquiv d p) =
      c.slotEquiv d (adapted _ (a.r.degree k) p) := by
  apply Subtype.ext
  funext x
  change eval (c.read (a.κ k x)) p.val = eval (c.read x) (a.r.op k p.val)
  rw [a.substitute]
  have h : c.read (a.κ k x) = a.q k (c.read x) := by
    rw [← c.inverse (a.q _ _), a.chart_eq, c.project, ← s.stable.2 _ (a.mem k),
      ← c.project, c.inverse]
  rw [h]

include a in
theorem models (h : ∀ d, InvariantUnder π (D d)) (hi : Function.Injective φ)
    (he : ∀ d, (Slot ι d).map φ = D d) :
    s.Models h (c.realization hi he) := by
  refine s.models_of_twist h _ a.χ a.κ a.onto ?_
  intro k d x
  obtain ⟨p, rfl⟩ := (c.slotEquiv d).surjective x
  rw [a.on_slot c s, c.realize_slot, c.realize_slot, a.acts]
  rfl

end CompactMotion
end BMSZ.Howe
