import CombUnipotent.Analysis.NativeChains
import CombUnipotent.Analysis.NativeRadicals

/-!
# A sufficient finiteness criterion for the two radical quotients

The two projections give a second route to the categorical assertion
in (6.9). This route uses each full lift only for compact admissibility
and the ascending chain condition.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup

open MeasureTheory QuotientDual StarExact.Decay BMSZ.Analysis.SectionTen.Moment
open HarishChandra Symplectic Heisenberg
attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right

variable {A : ClassicalGroup} {d : A.CoverData}
  {E Y : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  {π : A.G →* (E →L[ℂ] E)} {ρ : A.G →* (Y →L[ℂ] Y)}

theorem AdmissibleACC.descend (a : AdmissibleACC d π)
    (u : SmoothModerate A π) (v : SmoothModerate A ρ)
    (q : E →L[ℂ] Y) (hq : Function.Surjective q) (he : ∀ g x, q (π g x) = ρ g (q x)) :
    AdmissibleACC d ρ := by
  have := u.poly
  have := u.separated
  have := u.count
  have := v.poly
  have := v.separated
  have := separating (X := E)
  have := separating (X := Y)
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have := u.complete
  have hs (x) : Continuous fun k : A.native.K ↦ π (A.native.K.subtype k)⁻¹ x :=
    (u.strong x).comp continuous_subtypeVal.inv
  obtain ⟨D, ht, ha⟩ := a.ascending
  obtain ⟨B⟩ := D.exists_quotient q he hq
  refine ⟨a.admissible.descend q hq he, B, ?_, ?_⟩
  · have lift := fun y (hy : FiniteOrbit A.native.K.subtype ρ y) ↦
      finite_lift (dk := A.dk) hs (accepts_compact hs) hq he hy
    refine ⟨le_rfl, ?_, ?_⟩
    · intro k y hy
      obtain ⟨x, hx, rfl⟩ := lift y hy
      rw [← he]
      exact FiniteOrbit.map q he (ht.2.1 k x hx)
    intro j y hy
    obtain ⟨x, hx, rfl⟩ := lift y hy
    rw [← D.intertwines q he B]
    exact FiniteOrbit.map q he (ht.2.2 j x hx)
  let i := A.native.K.subtype
  let f (M : Parts (π := ρ) i B) : Parts (π := π) i D :=
    ⟨finiteSpace i π ⊓ M.val.comap q.toLinearMap, inf_le_left,
      fun k x hx ↦ ⟨ht.2.1 k x hx.1, show q (π (i k) x) ∈ M.val by
        rw [he]; exact M.prop.2.1 k _ hx.2⟩,
      fun j x hx ↦ ⟨ht.2.2 j x hx.1, show q (D.atLine j x) ∈ M.val by
        rw [D.intertwines q he B]; exact M.prop.2.2 j _ hx.2⟩⟩
  have inj : StrictMono f := by
    intro M N hmn
    refine lt_iff_le_not_ge.mpr ⟨fun _ hx ↦ ⟨hx.1, hmn.le hx.2⟩, fun le ↦ hmn.not_ge ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := finite_lift (dk := A.dk) hs (accepts_compact hs) hq he (N.prop.1 hy)
    exact (show x ∈ (f M).val from le (show x ∈ (f N).val from ⟨hx, hy⟩)).2
  exact (InvImage.wf f ha).mono (fun _ _ hlt ↦ inj hlt)

namespace SchrödingerPair

variable {S : ClassicalGroup} (P : SchrödingerPair S A)
  {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  {σ : A.G →* (V →L[ℂ] V)} {J : Pairing E V}
  {dg : Measure A.G} [dg.IsHaarMeasure]
  {p : Seminorm ℂ (CompletedTensor E (Model P.dim))}
  {q : Seminorm ℂ (CompletedTensor V (Model P.dim))} {c : ℝ}
  (I : MatrixIntegral dg (coefficients π J) (fun h ↦ P.ω.coeff (1,h)) p q c)
  (b : Contragredient P.source π σ J)

include b in
theorem dual_of_ascending
    (a : AdmissibleACC P.target (full P.ω π))
    (d : AdmissibleACC P.target (full P.ω (conjugateAction σ))) :
    Contragredient P.target ((Symplectic.target P.ω).onQuotient I)
      ((Symplectic.target P.ω).onRight I) (Pairing.reduce I.form) := by
  have := b.left.poly
  have := b.left.count
  have := b.right.conjugate.poly
  have := b.right.conjugate.count
  have := A.native.inv dg
  have : dg.IsMulRightInvariant := by
    rw [← Measure.inv_eq_self dg]
    infer_instance
  obtain ⟨u, v⟩ := P.radical_smooth I b
  obtain ⟨f, hf, _, _, he⟩ := project_input P.ω I
  obtain ⟨g, _, hg, _, hr⟩ := right_projection P.ω I b.pairing
  have m := a.descend (P.full_smooth π) u f hf.surjective he
  have n := d.conjugate.descend (P.full_smooth (conjugateAction σ)).conjugate v g hg hr
  exact m.dual n u v (QuotientDual.paired _ _)

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
