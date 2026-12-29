import CombUnipotent.Analysis.NativeFiniteSums

/-!
# Bilinear images of modules with the ascending chain condition

An infinitesimal operation on the first argument can be moved to
the second argument. This gives a uniform finite-dimensional image
from finite-dimensional images at individual vectors.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock

open Module

variable {V E Y I : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup Y] [Module ℂ Y] {D : I → Module.End ℂ V} {U : Submodule ℂ V}

def pairedInto (f : V →ₗ[ℂ] E →ₗ[ℂ] Y) (S : Submodule ℂ Y) : Submodule ℂ V where
  carrier := {p | ∀ x, f p x ∈ S}
  zero_mem' := fun x ↦ by simp
  add_mem' := fun {p q} hp hq x ↦ by
    rw [map_add, LinearMap.add_apply]
    exact S.add_mem (hp x) (hq x)
  smul_mem' := fun c p hp x ↦ by
    rw [map_smul, LinearMap.smul_apply]
    exact S.smul_mem _ (hp x)

theorem NoetherianAction.finite_pairs (h : NoetherianAction D U)
    (f : V →ₗ[ℂ] E →ₗ[ℂ] Y) (B : I → Module.End ℂ E)
    (hd : ∀ i p x, f (D i p) x + f p (B i x) = 0)
    (hf : ∀ p, FiniteDimensional ℂ (LinearMap.range (f p))) :
    ∃ S : Submodule ℂ Y, FiniteDimensional ℂ S ∧ ∀ p ∈ U, ∀ x, f p x ∈ S := by
  classical
  obtain ⟨s, hsub, hs⟩ := h.generators
  let S := ⨆ p ∈ s, LinearMap.range (f p)
  have hS : S.FG := by
    unfold S
    clear hs hsub
    induction s using Finset.induction_on with
    | empty => simpa using (Submodule.fg_bot (R := ℂ) (M := Y))
    | @insert p s _ ih =>
      rw [Finset.iSup_insert]
      exact (Module.Finite.iff_fg.mp (hf p)).sup ih
  have hi : InvariantUnder D (pairedInto f S) := by
    intro i p hp x
    rw [eq_neg_iff_add_eq_zero.mpr (hd i p x)]
    exact S.neg_mem (hp _)
  refine ⟨S, Module.Finite.iff_fg.mpr hS, fun _ hp ↦ hs _ hi ?_ hp⟩
  intro p hp x
  exact (le_iSup₂ (f := fun p _ ↦ LinearMap.range (f p)) p (show p ∈ s from hp))
    (LinearMap.mem_range_self _ x)

theorem NoetherianAction.range (h : NoetherianAction D U)
    (f : V →ₗ[ℂ] Y) {B : I → Module.End ℂ Y} (hd : ∀ i p, B i (f p) = f (D i p))
    (hf : ∀ p, ∃ q ∈ U, f q = f p) :
    NoetherianAction B (LinearMap.range f) := by
  have he : LinearMap.range f = U.map f := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨p, rfl⟩
      exact hf p
    rintro _ ⟨p, _, rfl⟩
    exact LinearMap.mem_range_self _ p
  rw [he]
  refine h.image f ?_ ?_
  · rintro i _ ⟨p, hp, rfl⟩
    exact ⟨_, h.stable i p hp, (hd i p).symm⟩
  intro M hM i p hp
  change f (D i p) ∈ M
  rw [← hd]
  exact hM i _ hp

end BMSZ.Analysis.SectionTen.Moment.Fock
