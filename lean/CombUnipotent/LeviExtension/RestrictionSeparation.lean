import CombUnipotent.LeviExtension.RestrictionEntries

/-! # Separation on the real compact preimage including the vacuum sheet -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct


open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} [TopologicalSpace s.realCompact]
  [FiniteDimensional ℂ V] (hc : CompactCoordinates s)

theorem separates_cover (hs : ClassicalCover s) (x y : s.realCompact)
    (he : ∀ i, separating hc i x = separating hc i y) : x = y := by
  apply Subtype.ext
  apply hs.faithful
  exact Prod.ext (pair_separates _ _ (fun i ↦ he (.inl i))) (he (.inr true))

theorem separates_star (i : V × V ⊕ Bool) :
    star (separating hc i) ∈ polynomials (separating hc) := by
  apply Algebra.subset_adjoin
  rcases i with i|b
  · exact ⟨.inl (Q.J i.1,Q.J i.2),ContinuousMap.ext fun k ↦ (pair_star s i k).symm⟩
  · cases b
    · exact ⟨.inr true,(star_star (compactVac hc)).symm⟩
    · exact ⟨.inr false,rfl⟩

variable [IsTopologicalGroup s.realCompact]

omit [FiniteDimensional ℂ V] in
theorem left_vac_star (k : s.realCompact) :
    left s.realCompact k (star (compactVac hc)) =
      star (s.vacuum k.val⁻¹) • star (compactVac hc) := by
  change star (left s.realCompact k (compactVac hc)) = _
  rw [vacuum_left,star_smul]

theorem separates_left (i : V × V ⊕ Bool) (k : s.realCompact) :
    left s.realCompact k (separating hc i) ∈ polynomials (separating hc) := by
  have hi (j) : separating hc j ∈ polynomials (separating hc) :=
    Algebra.subset_adjoin (Set.mem_range_self _)
  rcases i with i|b
  · have he : left s.realCompact k (separating hc (.inl i)) =
        separating hc (.inl (i.1,s.rep k.val i.2)) :=
      ContinuousMap.ext fun x ↦ pair_left s i k.val x.val
    rw [he]
    exact hi _
  · cases b
    · rw [show separating hc (.inr false) = star (compactVac hc) from rfl,left_vac_star]
      exact Subalgebra.smul_mem _ (hi (.inr false)) _
    · rw [show separating hc (.inr true) = compactVac hc from rfl,vacuum_left]
      exact Subalgebra.smul_mem _ (hi (.inr true)) _

theorem separates_finite (i : V × V ⊕ Bool) :
    FiniteDimensional ℂ (Howe.orbit (left s.realCompact) (separating hc i)) := by
  rcases i with i|b
  · exact matrix_finite (pair_matrix s i) _ fun _ ↦ rfl
  · cases b
    · apply finite_in _ (Submodule.fg_span_singleton (R := ℂ) (star (compactVac hc)))
      intro k
      rw [show separating hc (.inr false) = star (compactVac hc) from rfl,left_vac_star]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · exact vacuum_finite hc

end BMSZ.Theory.LeviExtension.CompactBase
