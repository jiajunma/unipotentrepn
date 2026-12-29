import CombUnipotent.Analysis.NativeCategory
import CombUnipotent.Analysis.NativeConjugate

/-!
# Complex conjugation in the Casselman–Wallach category

Conjugate the noncompact real derivatives before complex linear extension.
The entire lattice of Harish-Chandra submodules is carried along by the
semilinear bijection. Unitarizability then gives an explicit contragredient.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen

open QuotientDual StarExact.Decay BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open BMSZ.Analysis.Positive Bar
open scoped ComplexConjugate

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]

namespace HarishChandra

variable {V G K I : Type} [Group G] [Group K] [AddCommGroup V] [Module ℂ V]
  {i : K →* G} {π : G →* (E →L[ℂ] E)} {P : Paths V G I}

theorem unbar {y : Bar E} (h : FiniteOrbit i (conjugateAction π) y) :
    FiniteOrbit i π (ofBar y) := by
  have hf := (Module.Finite.iff_fg.mp h).map ofBar.toLinearMap
  rw [Submodule.map_span, ← Set.range_comp] at hf
  exact Module.Finite.iff_fg.mpr hf

def dualTest (L : Bar E →L[ℂ] ℂ) : E →L[ℂ] ℂ :=
  (starL ℂ).toContinuousLinearMap.comp (L.comp toBar)

omit [IsTopologicalAddGroup E] in
theorem scalar (L : Bar E →L[ℂ] ℂ) (x : E) : Complex.conjCLE (dualTest L x) = L (toBar x) :=
  star_star _

def conjugateDifferential (D : Differential P π) : Differential P (conjugateAction π) where
  atLine j := toBar.toLinearMap.comp ((D.atLine j).comp ofBar.toLinearMap)
  deriv j y L := by
    have h := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      (D.deriv j (ofBar y) (dualTest L))
    have e : Complex.conjCLE ∘ (fun t ↦ dualTest L (π (P.line j t) (ofBar y))) =
        (fun t ↦ L (conjugateAction π (P.line j t) y)) :=
      funext fun _ ↦ scalar L _
    change HasDerivAt (Complex.conjCLE ∘ _) (Complex.conjCLE (dualTest L _)) 0 at h
    rw [e, scalar] at h
    exact h

theorem FiniteLength.conjugate {D : Differential P π} (h : FiniteLength (π := π) i D) :
    FiniteLength (π := conjugateAction π) i (conjugateDifferential (π := π) D) := by
  have hc (x : E) (hx : x ∈ finiteSpace i π) : toBar x ∈ finiteSpace i (conjugateAction π) :=
    FiniteOrbit.conjugate (i := i) (π := π) hx
  let f (N : Parts (π := conjugateAction π) i (conjugateDifferential (π := π) D)) :
      Parts (π := π) i D :=
    ⟨N.val.comap toBar.toLinearMap, fun _ hx ↦ unbar (π := π) (i := i) (N.prop.1 hx),
      fun k x hx ↦ N.prop.2.1 k (toBar x) hx, fun j x hx ↦ N.prop.2.2 j (toBar x) hx⟩
  have hs : StrictMono f := by
    intro M N hmn
    refine lt_iff_le_not_ge.mpr ⟨fun _ hx ↦ hmn.le hx, fun le ↦ hmn.not_ge ?_⟩
    exact fun y hy ↦ le (show ofBar y ∈ (f N).val from hy)
  exact ⟨⟨le_rfl, fun k y hy ↦ hc _ (h.stable.2.1 k _ (unbar (π := π) (i := i) hy)),
    fun j y hy ↦ hc _ (h.stable.2.2 j _ (unbar (π := π) (i := i) hy))⟩,
    (InvImage.wf f h.acc).mono (fun _ _ hlt ↦ hs hlt),
    (InvImage.wf f h.dcc).mono (fun _ _ hlt ↦ hs hlt)⟩

end HarishChandra

namespace InductionStep.ClassicalGroup

open HarishChandra

variable {A : ClassicalGroup} {d : A.CoverData} {π : A.G →* (E →L[ℂ] E)}

theorem SmoothModerate.conjugate (a : SmoothModerate A π) :
    SmoothModerate A (conjugateAction π) := by
  have := a.poly
  have := a.count
  have := a.separated
  refine ⟨inferInstance, inferInstance, inferInstance, a.complete,
    fun y ↦ toBar.continuous.comp (a.strong (ofBar y)), ?_, ?_⟩
  · intro p hp y L
    have h := Complex.conjCLE.contDiff.comp (a.smooth p hp (ofBar y) (dualTest L))
    have e : Complex.conjCLE ∘ (fun t ↦ dualTest L (π (p t) (ofBar y))) =
        (fun t ↦ L (conjugateAction π (p t) y)) := funext fun _ ↦ scalar L _
    rwa [e] at h
  intro p hp
  obtain ⟨n, q, hq, hb⟩ := a.growth (p.comp toBar.toLinearMap) (hp.comp toBar.continuous)
  exact ⟨n, q.comp ofBar.toLinearMap, hq.comp ofBar.continuous, fun g y ↦ hb g (ofBar y)⟩

theorem CasselmanWallach.conjugate (a : CasselmanWallach d π) :
    CasselmanWallach d (conjugateAction π) := by
  obtain ⟨D, hD⟩ := a.length
  exact ⟨a.toSmoothModerate.conjugate, _, hD.conjugate⟩

/-- The contragredient of a unitarizable input in the sense of JAMS, p. 34. -/
theorem CasselmanWallach.unitary_dual (a : CasselmanWallach d π)
    {F : Form E} (h : UnitaryForm (fun g ↦ π g) F) :
    Contragredient d π (conjugateAction π) (conjugatePair F) :=
  ⟨a, a.conjugate, paired_conjugate h⟩

end InductionStep.ClassicalGroup
end BMSZ.Analysis.SectionTen
