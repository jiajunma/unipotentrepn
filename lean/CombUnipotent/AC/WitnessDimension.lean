import CombUnipotent.AC.DimensionInputs
import CombUnipotent.AC.SupportNonempty
import CombUnipotent.AC.SupportInduction

/-! # A supported point on the top stratum by dimension comparison -/

noncomputable section
namespace BMSZ
open BMSZ.AC Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

variable [FiniteDimensional ℂ V]

/-- The dimension contradiction takes place entirely in the same Lie dual. -/
theorem AC.dense_of_bounds (ho : TopStratum s) (hg : SymbolGrowth s)
    (hb : StrictBoundary Q) : DenseWitness s := by
  intro hs X _ _ M hi F hF ha
  obtain ⟨ys,hy,hm,hd⟩ := ho hs X M hi
  have := hi.1
  have hne := Symbols.nonempty_of_good hF ha
  have h : ¬ Disjoint (Symbols.support Q F.Gr) (shape Q ys) := by
    intro h
    exact (hb ys hy _ hne (fun _ hx ↦ hx.1) (Symbols.of_bounded hF ha hm) h).not_ge
      (hd.trans (hg X M F hF ha))
  obtain ⟨x,hx,he⟩ := Set.not_disjoint_iff.mp h
  exact ⟨x,hx,ys,he,hm⟩

/-- Construct the previous interface from three separately scoped statements. -/
theorem LocalAssumptions.DenseOrbit.of_bounds
    [LocalAssumptions.MaximalStratum s] [LocalAssumptions.GrowthOnSymbols s]
    [LocalAssumptions.CartanBoundary Q] : LocalAssumptions.DenseOrbit s :=
  ⟨dense_of_bounds LocalAssumptions.MaximalStratum.stratum
    LocalAssumptions.GrowthOnSymbols.growth LocalAssumptions.CartanBoundary.strict⟩

theorem AC.comparison_of_bounds [LocalAssumptions.MaximalStratum s]
    [LocalAssumptions.GrowthOnSymbols s] [LocalAssumptions.CartanBoundary Q]
    (ys : DualPart) : VoganComparison s ys := by
  let : LocalAssumptions.DenseOrbit s := LocalAssumptions.DenseOrbit.of_bounds
  exact HC.vogan_comparison ys

end BMSZ
