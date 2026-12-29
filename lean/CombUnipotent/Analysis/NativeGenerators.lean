import CombUnipotent.Analysis.NativeWeylChains
import CombUnipotent.Analysis.NativeCategory

/-!
# Generators for the polynomial types and the source module

The ascending chain condition gives a finite set testing containment
in any invariant linear subspace, even a subspace of a larger module.
For a source take both compact translations and all real derivatives.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen

open BMSZ.Analysis.SectionTen.Moment Fock StarExact.Decay

namespace Moment.Fock

variable {X Y I J : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {D : I → Module.End ℂ X} {C : J → Module.End ℂ Y} {U : Submodule ℂ X}

theorem NoetherianAction.generators (h : NoetherianAction D U) :
    ∃ s : Finset X, (s : Set X) ⊆ U ∧
      ∀ M : Submodule ℂ X, InvariantUnder D M → (s : Set X) ⊆ M → U ≤ M := by
  classical
  let gen (s : Finset X) : Submodule ℂ X :=
    sInf {M | InvariantUnder D M ∧ (s : Set X) ⊆ M}
  have sub (s : Finset X) (hs : (s : Set X) ⊆ U) : gen s ≤ U :=
    sInf_le (show InvariantUnder D U ∧ (s : Set X) ⊆ U from ⟨h.stable, hs⟩)
  have inv (s : Finset X) : InvariantUnder D (gen s) := by
    intro i x hx
    exact Submodule.mem_sInf.mpr fun M hM ↦ hM.1 i x (Submodule.mem_sInf.mp hx _ hM)
  let C : Set (InvariantParts D U) := {N | ∃ s : Finset X, (s : Set X) ⊆ U ∧ gen s = N.val}
  have h₀ : (↑(∅ : Finset X) : Set X) ⊆ U := by simp
  obtain ⟨N, ⟨s, hs, he⟩, hmax⟩ := h.acc.has_min C
    ⟨⟨gen ∅, sub ∅ h₀, inv ∅⟩, ∅, h₀, rfl⟩
  refine ⟨s, hs, fun M hM hsm ↦ ?_⟩
  suffices U ≤ gen s from this.trans (sInf_le (show InvariantUnder D M ∧ (s : Set X) ⊆ M from
    ⟨hM, hsm⟩))
  intro x hx
  let t := insert x s
  have ht : (t : Set X) ⊆ U := by simp only [t, Finset.coe_insert, Set.insert_subset_iff]; exact ⟨hx, hs⟩
  have hn : gen s ≤ gen t := by
    apply le_sInf
    intro V hv
    exact sInf_le (show InvariantUnder D V ∧ (s : Set X) ⊆ V from
      ⟨hv.1, fun y hy ↦ hv.2 (Finset.mem_insert_of_mem hy)⟩)
  have hx' : x ∈ gen t := Submodule.mem_sInf.mpr fun V hv ↦ hv.2 (Finset.mem_insert_self x s)
  by_contra hnx
  have hlt : gen s < gen t := lt_of_le_not_ge hn fun hl ↦ hnx (hl hx')
  rw [he] at hlt
  exact hmax ⟨gen t, sub t ht, inv t⟩ ⟨t, ht, rfl⟩ hlt

theorem NoetherianAction.image (h : NoetherianAction D U) (f : X →ₗ[ℂ] Y)
    (hU : InvariantUnder C (U.map f))
    (he : ∀ M : Submodule ℂ Y, InvariantUnder C M → InvariantUnder D (M.comap f)) :
    NoetherianAction C (U.map f) := by
  let g (M : InvariantParts C (U.map f)) : InvariantParts D U :=
    ⟨U ⊓ M.val.comap f, inf_le_left,
      fun i x hx ↦ ⟨h.stable i x hx.1, he M.val M.prop.2 i x hx.2⟩⟩
  have hg : StrictMono g := by
    intro M N hmn
    refine lt_iff_le_not_ge.mpr ⟨fun _ hx ↦ ⟨hx.1, hmn.le hx.2⟩, fun le ↦ hmn.not_ge ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := N.prop.1 hy
    exact (show x ∈ (g M).val from le (show x ∈ (g N).val from ⟨hx, hy⟩)).2
  exact ⟨hU, (InvImage.wf g h.acc).mono (fun _ _ hlt ↦ hg hlt)⟩

end Moment.Fock

namespace HarishChandra

variable {G V K I E : Type} [Group G] [Group K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {i : K →* G} {π : G →* (E →L[ℂ] E)} {P : Paths V G I} {D : Differential P π}

theorem FiniteLength.generators (h : FiniteLength (π := π) i D) :
    ∃ s : Finset E, (s : Set E) ⊆ finiteSpace i π ∧
      ∀ M : Submodule ℂ E, (∀ k x, x ∈ M → π (i k) x ∈ M) →
        InvariantUnder D.atLine M → (s : Set E) ⊆ M → finiteSpace i π ≤ M := by
  let R : K ⊕ I → Module.End ℂ E :=
    Sum.elim (fun k ↦ (π (i k)).toLinearMap) D.atLine
  let f (N : InvariantParts R (finiteSpace i π)) : Parts (π := π) i D :=
    ⟨N.val, N.prop.1, fun k ↦ N.prop.2 (.inl k), fun j ↦ N.prop.2 (.inr j)⟩
  have hf : NoetherianAction R (finiteSpace i π) :=
    ⟨fun j ↦ Sum.casesOn j h.stable.2.1 h.stable.2.2,
      (InvImage.wf f h.acc).mono (fun _ _ hlt ↦ hlt)⟩
  obtain ⟨s, hs, ht⟩ := hf.generators
  exact ⟨s, hs, fun M hM hD ↦ ht M (fun j ↦ Sum.casesOn j hM hD)⟩

end HarishChandra
end BMSZ.Analysis.SectionTen
