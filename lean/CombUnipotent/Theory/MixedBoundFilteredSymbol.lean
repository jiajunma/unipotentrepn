import CombUnipotent.Theory.MixedBoundFilteredCyclic

/-! # Finite-variable control of the symbol algebra -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open Module
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R]
variable (B : Filtered R)


theorem finite_symbols : (Submodule.span ℂ (Set.range (filtration B).act)).FG := by
  refine (B.fg.map (Algebra.lmul ℂ R).toLinearMap).of_le (Submodule.span_le.mpr ?_)
  rintro _ ⟨a,rfl⟩
  exact ⟨_,((coordinates B).choose a).prop,rfl⟩

theorem symbol_noetherian : IsNoetherian (Poly B.V) (filtration B).Gr := by
  obtain ⟨A,hA,h⟩ := finite_algebra (finite_symbols B)
  have htop : Submodule.span A {identity_symbol B} = ⊤ := by
    have hu := generates_all B (Submodule.span (Poly B.V) {identity_symbol B})
      (Submodule.subset_span (Set.mem_singleton _))
    apply top_unique
    intro z _
    obtain ⟨p,hp⟩ := Submodule.mem_span_singleton.mp (hu z)
    obtain ⟨q,hq⟩ := h p
    exact Submodule.mem_span_singleton.mpr ⟨q,(hq _).trans hp⟩
  have : Module.Finite A (filtration B).Gr :=
    ⟨htop ▸ Submodule.fg_span (R := A) (Set.finite_singleton (identity_symbol B))⟩
  exact isNoetherian_of_tower A (inferInstance : IsNoetherian A (filtration B).Gr)

end BMSZ.Theory.MixedBound
