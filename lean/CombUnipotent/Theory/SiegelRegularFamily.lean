import CombUnipotent.Theory.SiegelRegularFull

/-! # Ordinary one-sided classification implies a two-sided type list -/

noncomputable section

namespace BMSZ.Theory.SiegelRegular
open Module
open scoped Classical

variable {H : Type} [Group H]
  {U V W : Submodule ℂ (H → ℂ)}

theorem orbit_span {ι : Type} (f : ι → H → ℂ) :
    orbit (Submodule.span ℂ (Set.range f)) =
      Submodule.span ℂ (Set.range fun p : H × ι ↦ right p.1 (f p.2)) := by
  apply le_antisymm
  · apply iSup_le
    intro g
    rw [Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_,⟨r,rfl⟩,rfl⟩
    exact ⟨⟨g,r⟩,rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨g,r⟩,rfl⟩
  exact translated _ (Submodule.subset_span (Set.mem_range_self _))

theorem Full.restrict (h : Full W) : ∃ U ≤ W, Simple U := by
  have := h.finite
  let S := {U | U ≤ W ∧ Stable U ∧ U ≠ ⊥}
  have ha : W ∈ S := ⟨le_rfl,h.stable.1,h.nonzero⟩
  let d (U : Submodule ℂ (H → ℂ)) := finrank ℂ U
  obtain ⟨U,⟨hu,hs,hn⟩,hmin⟩ := (measure d).wf.has_min S ⟨W,ha⟩
  have hf := Submodule.finiteDimensional_of_le hu
  refine ⟨U,hu,hf,hs,hn,fun V hv hk he ↦ ?_⟩
  by_contra ht
  exact hmin V ⟨hv.trans hu,hk,he⟩ (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge hv ht))

variable [TopologicalSpace H] {ι : Type}

/-- One-sided classification of finite-dimensional submodules of
continuous functions. The test modules are concrete subspaces. -/
structure ListOf (B : ι → Submodule ℂ (H → ℂ)) : Prop where
  simple : ∀ i, Simple (B i)
  classify : ∀ W : Submodule ℂ (H → ℂ), Simple W →
    (∀ f ∈ W, Continuous f) → ∃ i, Nonempty (Copy (B i) W)

variable {B : ι → Submodule ℂ (H → ℂ)} (l : ListOf B)
include l

theorem ListOf.classification (h : Full W) (hc : ∀ f ∈ W, Continuous f) :
    ∃ i, W = orbit (B i) := by
  obtain ⟨U,hu,hk⟩ := h.restrict
  obtain ⟨i,⟨e⟩⟩ := l.classify U hk (fun f hf ↦ hc f (hu hf))
  exact ⟨i,(l.simple i).identifies h ⟨e.f,fun v ↦ hu (e.maps v),e.faithful,e.equivariant⟩⟩

theorem ListOf.occurs (i : ι) : Full (orbit (B i)) := (l.simple i).full

end BMSZ.Theory.SiegelRegular
