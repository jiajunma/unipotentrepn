import CombUnipotent.Analysis.IntegralCycleFamilyBar
import CombUnipotent.Analysis.QuotientDualGenerated

/-!
# Realization of an invariant inner product in an independent smooth dual

The conjugate carries the source topology. The representation and the
pairing come from the given action and form, before applying the uniqueness
theorem for duals. Neither a conjugation into the chosen dual nor density
of its image is an assumption.
-/

noncomputable section
namespace BMSZ.Analysis.QuotientDual

open MeasureTheory BMSZ.Analysis.Positive SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Bar
open scoped ComplexConjugate

variable {G K : Type*} [Group G] [Group K] {i : K →* G}
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  {π : G →* (E →L[ℂ] E)} {F : Form E}

def conjugateAction (π : G →* (E →L[ℂ] E)) : G →* (Bar E →L[ℂ] Bar E) where
  toFun g := toBar.comp ((π g).comp ofBar)
  map_one' := by
    ext x
    change toBar (π 1 (ofBar x)) = x
    rw [map_one]
    rfl
  map_mul' g h := by
    ext x
    change toBar (π (g*h) (ofBar x)) = _
    rw [map_mul]
    rfl

def conjugatePair (F : Form E) : Pairing E (Bar E) :=
  (F.comp ofBar.toLinearMap).flip

theorem paired_conjugate (h : UnitaryForm (fun g ↦ π g) F) :
    Paired π (conjugateAction π) (conjugatePair F) where
  continuous := h.continuous.comp ((ofBar.continuous.comp continuous_snd).prodMk continuous_fst)
  left x hx := by
    by_contra hne
    have he : F x x = 0 := hx (toBar x)
    simpa [he] using h.positive x hne
  right y hy := by
    suffices ofBar y = 0 from this
    by_contra hne
    have he : F (ofBar y) (ofBar y) = 0 := hy (ofBar y)
    simpa [he] using h.positive _ hne
  adjoint g x y := by
    have he := h.invariant g (ofBar y) (π g⁻¹ x)
    have hi : π g (π g⁻¹ x) = x := by
      change (π g * π g⁻¹) x = x
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    rw [hi] at he
    exact he

theorem FiniteOrbit.conjugate {x : E} (h : FiniteOrbit i π x) :
    FiniteOrbit i (conjugateAction π) (toBar x) := by
  have hf := (Module.Finite.iff_fg.mp h).map toBar.toLinearMap
  rw [Submodule.map_span, ← Set.range_comp] at hf
  exact Module.Finite.iff_fg.mpr hf

variable [TopologicalSpace G] [MeasurableSpace G] {dg : Measure G} {r : G → ℝ}
  [IsTopologicalAddGroup E]

theorem SchwartzGenerated.conjugate (a : SchwartzGenerated dg r i π) :
    SchwartzGenerated dg r i (conjugateAction π) where
  strong y := toBar.continuous.comp (a.strong (ofBar y))
  moderate y p hp := a.moderate (ofBar y) (p.comp toBar.toLinearMap) (hp.comp toBar.continuous)
  generate y := by
    obtain ⟨n, f, x, hf, hx, hy⟩ := a.generate (ofBar y)
    refine ⟨n, fun j g ↦ conj (f j g), fun j ↦ toBar (x j), ?_,
      fun j ↦ (hx j).conjugate, fun L ↦ ?_⟩
    · intro j
      refine ⟨continuous_star.comp (hf j).1, fun m ↦ ?_⟩
      simpa only [Complex.norm_conj] using (hf j).2 m
    let l : E →L[ℂ] ℂ := (starL ℂ).toContinuousLinearMap.comp (L.comp toBar)
    have he := congrArg (starRingEnd ℂ) (hy l)
    have hs (z : E) : conj (l z) = L (toBar z) := star_star _
    simp only [hs, map_sum, ← integral_conj, map_mul] at he
    exact he

variable [BorelSpace G] [SecondCountableTopology G] [SigmaFinite dg]
  [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] {dk : Measure K} [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]
  [PolynormableSpace ℂ E] [FirstCountableTopology E]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [PolynormableSpace ℂ V] [FirstCountableTopology V] {σ : G →* (V →L[ℂ] V)}
  {J : Pairing E V}

/-- For an arbitrary invariant inner product, the chosen smooth dual is
isomorphic to the conjugate. The intertwiner represents this very form. -/
theorem Paired.realization (b : Paired π σ J) (h : UnitaryForm (fun g ↦ π g) F)
    (he : @CompleteSpace E (IsTopologicalAddGroup.rightUniformSpace _))
    (hv : @CompleteSpace V (IsTopologicalAddGroup.rightUniformSpace _))
    (hi : Continuous i) (ha : Admissible dk i π)
    (a : SchwartzGenerated dg r i π) (d : SchwartzGenerated dg r i σ) :
    ∃ f : E ≃L⋆[ℂ] V, realize J f.toContinuousLinearMap = F ∧
      ∀ g x, f (π g x) = σ g (f x) := by
  let uE : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  let uV : UniformSpace V := IsTopologicalAddGroup.rightUniformSpace _
  let uB : UniformSpace (Bar E) := IsTopologicalAddGroup.rightUniformSpace _
  have aE : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have aV : IsUniformAddGroup V := isUniformAddGroup_of_addCommGroup
  have aB : IsUniformAddGroup (Bar E) := isUniformAddGroup_of_addCommGroup
  have cB : CompleteSpace (Bar E) := he
  obtain ⟨e, hJ, hσ⟩ := identify_admissible (U := Bar E) (V := E) (W := V)
    (paired_conjugate h) b hi ha a.conjugate d
  let c : E ≃L⋆[ℂ] Bar E :=
    ⟨⟨toBar.toLinearMap, ofBar, fun _ ↦ rfl, fun _ ↦ rfl⟩, toBar.continuous, ofBar.continuous⟩
  refine ⟨c.trans e, ?_, fun g x ↦ hσ g (toBar x)⟩
  ext x y
  exact hJ y (toBar x)

end BMSZ.Analysis.QuotientDual
