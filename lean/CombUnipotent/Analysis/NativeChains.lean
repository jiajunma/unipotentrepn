import CombUnipotent.Analysis.NativeAnnihilator
import CombUnipotent.Analysis.NativeBar
import CombUnipotent.Analysis.NativeQuotient
import CombUnipotent.Analysis.OpenCellGeometryKernels

/-!
# Finite length from admissibility and the two ascending chain conditions

The hypotheses concern the algebraic modules of compact finite vectors.
No maximality, length or irreducibility of a full theta lift is required.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen

open MeasureTheory QuotientDual StarExact.Decay BMSZ.Analysis.SectionTen.Moment
open Moment.Cycle.Stabilizer.FamilyBounds Bar
open scoped ComplexConjugate

variable {E Y : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y]

namespace InductionStep.ClassicalGroup

open HarishChandra
attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right

variable {A : ClassicalGroup} {d : A.CoverData}
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (Y →L[ℂ] Y)} {J : Pairing E Y}

/-- Compact admissibility and the ascending chain condition, with
stability of compact finite vectors under the prescribed derivatives. -/
structure AdmissibleACC (d : A.CoverData) (π : A.G →* (E →L[ℂ] E)) : Prop where
  admissible : Admissible A.dk A.native.K.subtype π
  ascending : ∃ D : Differential (A.native.paths d.finite) π,
    HarishChandra.Stable (π := π) A.native.K.subtype D (finiteSpace A.native.K.subtype π) ∧
      WellFounded ((· > ·) : Parts (π := π) A.native.K.subtype D → _ → Prop)

theorem AdmissibleACC.length (a : AdmissibleACC d π) (c : AdmissibleACC d σ)
    (u : SmoothModerate A π) (v : SmoothModerate A σ) (b : QuotientDual.Paired π σ J) :
    CasselmanWallach d π := by
  obtain ⟨D, hs, ha⟩ := a.ascending
  obtain ⟨B, ht, hb⟩ := c.ascending
  have := u.poly
  have := u.separated
  have := v.poly
  have := v.count
  have := v.separated
  have := separating (X := Y)
  let : UniformSpace Y := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup Y := isUniformAddGroup_of_addCommGroup
  have := v.complete
  have hσ (y) : Continuous fun k : A.native.K ↦ σ (A.native.K.subtype k)⁻¹ y :=
    (v.strong y).comp continuous_subtypeVal.inv
  refine ⟨u, D, hs, ha, descending_of_paired b ?_ ht hb ?_⟩
  · intro j t
    have l := (A.native.axes d.finite).axis j
    exact inv_eq_of_mul_eq_one_right (by rw [← l.add, add_neg_cancel, l.zero])
  exact fun M _ hx hn ↦ algebraic_separation b a.admissible
    (fun x ↦ (u.strong x).comp continuous_subtypeVal) hσ (accepts_compact hσ)
    M.val M.prop.1 M.prop.2.1 hx hn

theorem AdmissibleACC.dual (a : AdmissibleACC d π) (c : AdmissibleACC d σ)
    (u : SmoothModerate A π) (v : SmoothModerate A σ) (b : QuotientDual.Paired π σ J) :
    Contragredient d π σ J := by
  refine ⟨a.length c u v b, c.length a v u (J := J.flip) ?_, b⟩
  refine ⟨b.continuous.comp continuous_swap, b.right, b.left, ?_⟩
  intro g y x
  change J (π g x) y = J x (σ g⁻¹ y)
  rw [b.adjoint, inv_inv]

theorem AdmissibleACC.conjugate (a : AdmissibleACC d π) :
    AdmissibleACC d (conjugateAction π) := by
  constructor
  · intro κ hc hf
    obtain ⟨S, hS, ha⟩ := a.admissible (star κ) hc.star (OpenCell.Kernels.conjugate hf)
    refine ⟨S.map toBar.toLinearMap, Module.Finite.iff_fg.mpr
      ((Module.Finite.iff_fg.mp hS).map _), fun y ↦ ?_⟩
    obtain ⟨x, hx, he⟩ := ha (ofBar y)
    refine ⟨toBar x, ⟨x, hx, rfl⟩, fun L ↦ ?_⟩
    have h := congrArg (starRingEnd ℂ) (he (dualTest L))
    have hh (z : E) : conj (dualTest L z) = L (toBar z) := star_star _
    have hk (k) : conj (star κ k) = κ k := star_star _
    simp only [hh, ← integral_conj, map_mul, hk] at h
    exact h
  obtain ⟨D, ht, ha⟩ := a.ascending
  have hc (x : E) (hx : x ∈ finiteSpace A.native.K.subtype π) :
      toBar x ∈ finiteSpace A.native.K.subtype (conjugateAction π) :=
    FiniteOrbit.conjugate (i := A.native.K.subtype) (π := π) hx
  let B := conjugateDifferential (π := π) D
  let f (N : Parts (π := conjugateAction π) A.native.K.subtype B) :
      Parts (π := π) A.native.K.subtype D :=
    ⟨N.val.comap toBar.toLinearMap, fun _ hx ↦ unbar (π := π) (i := A.native.K.subtype) (N.prop.1 hx),
      fun k x hx ↦ N.prop.2.1 k (toBar x) hx, fun j x hx ↦ N.prop.2.2 j (toBar x) hx⟩
  have hs : StrictMono f := by
    intro M N hmn
    refine lt_iff_le_not_ge.mpr ⟨fun _ hx ↦ hmn.le hx, fun le ↦ hmn.not_ge ?_⟩
    exact fun y hy ↦ le (show ofBar y ∈ (f N).val from hy)
  refine ⟨B, ⟨le_rfl, ?_, ?_⟩, (InvImage.wf f ha).mono (fun _ _ hlt ↦ hs hlt)⟩
  · exact fun k y hy ↦ hc _ (ht.2.1 k _ (unbar (π := π) (i := A.native.K.subtype) hy))
  exact fun j y hy ↦ hc _ (ht.2.2 j _ (unbar (π := π) (i := A.native.K.subtype) hy))

end InductionStep.ClassicalGroup
end BMSZ.Analysis.SectionTen
