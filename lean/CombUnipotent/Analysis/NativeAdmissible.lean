import CombUnipotent.Analysis.NativeCategory

/-!
# Compact admissibility from the algebraic length hypothesis

The noncompact axes are finite in number. Each cyclic (g,K)-submodule
therefore lies in a countable union of finite-dimensional spaces. The
ascending chain condition suffices for this to hold on the whole module.
Apply Baire category to the spaces of intertwining tuples.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen

open MeasureTheory QuotientDual StarExact.Decay Moment
open scoped Classical

namespace HarishChandra

variable {V G K I E : Type} [Group G] [Group K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {i : K →* G} {π : G →* (E →L[ℂ] E)} {P : Paths V G I} {D : Differential P π}

/-- A single step adjoins the compact translates and all basis derivatives. -/
def Step (i : K →* G) (D : Differential P π) (S T : Submodule ℂ E) : Prop :=
  S ≤ T ∧ (∀ k x, x ∈ S → π (i k) x ∈ T) ∧ ∀ j x, x ∈ S → D.atLine j x ∈ T

variable [Finite I] (h : FiniteLength (π := π) i D)

include h in
theorem enlarge (S : Submodule ℂ E) (hs : S.FG) (ha : S ≤ finiteSpace i π) :
    ∃ T : Submodule ℂ E, T.FG ∧ T ≤ finiteSpace i π ∧ Step (π := π) i D S T := by
  induction S, hs using Submodule.fg_induction with
  | singleton x =>
    have hx := ha (Submodule.mem_span_singleton_self x)
    let U := Submodule.span ℂ (Set.range fun k ↦ π (i k) x)
    let V := Submodule.span ℂ (Set.range fun j ↦ D.atLine j x)
    have hu : FiniteDimensional ℂ U := hx
    have hv : V.FG := Submodule.fg_span (Set.finite_range _)
    refine ⟨U ⊔ V, (Module.Finite.iff_fg.mp hu).sup hv, sup_le ?_ ?_, ?_, ?_, ?_⟩
    · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun k ↦ h.stable.2.1 k x hx)
    · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j ↦ h.stable.2.2 j x hx)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      have hm : π (i 1) x ∈ U := Submodule.subset_span (Set.mem_range_self 1)
      rw [map_one, map_one] at hm
      exact Submodule.mem_sup_left hm
    · intro k y hy
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [map_smul]
      exact Submodule.mem_sup_left (U.smul_mem _ (Submodule.subset_span (Set.mem_range_self k)))
    intro j y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smul]
    exact Submodule.mem_sup_right (V.smul_mem _ (Submodule.subset_span (Set.mem_range_self j)))
  | sup S T _ _ ih jh =>
    obtain ⟨U, hu, hau, hsu, hku, hdu⟩ := ih (le_sup_left.trans ha)
    obtain ⟨W, hw, haw, htw, hkw, hdw⟩ := jh (le_sup_right.trans ha)
    refine ⟨U ⊔ W, hu.sup hw, sup_le hau haw, sup_le_sup hsu htw, ?_, ?_⟩
    · intro k z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
      rw [map_add]
      exact Submodule.add_mem_sup (hku k x hx) (hkw k y hy)
    intro j z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add]
    exact Submodule.add_mem_sup (hdu j x hx) (hdw j y hy)

def Exhausted (M : Submodule ℂ E) : Prop :=
  ∃ U : ℕ → Submodule ℂ E, (∀ n, (U n).FG) ∧ ∀ x ∈ M, ∃ n, x ∈ U n

omit [TopologicalSpace E] [IsTopologicalAddGroup E] in
theorem Exhausted.sup {M N : Submodule ℂ E} (hm : Exhausted M) (hn : Exhausted N) :
    Exhausted (M ⊔ N) := by
  obtain ⟨U, hu, h₁⟩ := hm
  obtain ⟨W, hw, h₂⟩ := hn
  refine ⟨fun n ↦ U n.unpair.1 ⊔ W n.unpair.2, fun _ ↦ (hu _).sup (hw _), ?_⟩
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨m, hxm⟩ := h₁ x hx
  obtain ⟨n, hyn⟩ := h₂ y hy
  exact ⟨Nat.pair m n, by simpa only [Nat.unpair_pair] using Submodule.add_mem_sup hxm hyn⟩

include h

theorem cyclic (x : E) (hx : x ∈ finiteSpace i π) :
    ∃ M : Parts (π := π) i D, Exhausted M.val ∧ x ∈ M.val := by
  let L := {S : Submodule ℂ E // S.FG ∧ S ≤ finiteSpace i π}
  have grow (S : L) : ∃ T : L, Step (π := π) i D S.val T.val := by
    obtain ⟨T, ht, hat, he⟩ := enlarge h S S.prop.1 S.prop.2
    exact ⟨⟨T, ht, hat⟩, he⟩
  choose f hf using grow
  let F : ℕ → L := Nat.rec ⟨Submodule.span ℂ {x}, Submodule.fg_span_singleton _,
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)⟩ (fun _ S ↦ f S)
  let U (n : ℕ) := (F n).val
  have hm : Monotone U := monotone_nat_of_le_succ fun n ↦ (hf (F n)).1
  have he {y : E} := Submodule.mem_iSup_of_directed U hm.directed_le (x := y)
  have hs : Stable (π := π) i D (⨆ n, U n) := by
    refine ⟨iSup_le (fun n ↦ (F n).prop.2), ?_, ?_⟩
    · intro k y hy
      obtain ⟨n, hn⟩ := he.mp hy
      exact Submodule.mem_iSup_of_mem (n+1) ((hf (F n)).2.1 k y hn)
    intro j y hy
    obtain ⟨n, hn⟩ := he.mp hy
    exact Submodule.mem_iSup_of_mem (n+1) ((hf (F n)).2.2 j y hn)
  exact ⟨⟨_, hs⟩, ⟨U, fun n ↦ (F n).prop.1, fun _ hy ↦ he.mp hy⟩,
    Submodule.mem_iSup_of_mem 0 (Submodule.mem_span_singleton_self x)⟩

theorem FiniteLength.countable : CountableTypes i π := by
  let pool : Set (Parts (π := π) i D) := {M | Exhausted M.val}
  have hne : pool.Nonempty := by
    obtain ⟨M, hm, _⟩ := cyclic h 0 (Submodule.zero_mem _)
    exact ⟨M, hm⟩
  obtain ⟨M, hm, hmax⟩ := h.acc.has_min pool hne
  have hM : Exhausted M.val := hm
  obtain ⟨U, hu, he⟩ := hM
  refine ⟨U, fun n ↦ Module.Finite.iff_fg.mpr (hu n), fun x hx ↦ he x ?_⟩
  obtain ⟨N, hn, hnx⟩ := cyclic h x hx
  have hs : Stable (π := π) i D (M.val ⊔ N.val) := by
    refine ⟨sup_le M.prop.1 N.prop.1, ?_, ?_⟩
    · intro k z hz
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
      rw [map_add]
      exact Submodule.add_mem_sup (M.prop.2.1 k u hu) (N.prop.2.1 k v hv)
    intro j z hz
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add]
    exact Submodule.add_mem_sup (M.prop.2.2 j u hu) (N.prop.2.2 j v hv)
  have le : M.val ⊔ N.val ≤ M.val := by
    by_contra hnle
    exact hmax ⟨_, hs⟩ (Exhausted.sup hm hn) (show M.val < M.val ⊔ N.val from lt_of_le_not_ge le_sup_left hnle)
  exact le (Submodule.mem_sup_right hnx)

end HarishChandra

namespace InductionStep.ClassicalGroup

attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right

variable {A : ClassicalGroup} {d : A.CoverData} {E : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {π : A.G →* (E →L[ℂ] E)}

theorem CasselmanWallach.admissible (a : CasselmanWallach d π) :
    Admissible A.dk A.native.K.subtype π := by
  obtain ⟨D, hD⟩ := a.length
  have := a.poly
  have := a.separated
  have := a.count
  have hm := hD.countable.irreducible a.complete
  exact InductionStep.admissible a.complete
    (fun x ↦ (a.strong x).comp continuous_subtypeVal.inv) hm

end InductionStep.ClassicalGroup
end BMSZ.Analysis.SectionTen
