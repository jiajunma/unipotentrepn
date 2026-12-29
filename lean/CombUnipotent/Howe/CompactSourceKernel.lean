import CombUnipotent.Howe.CompactMatrixTest

/-!
# The integral and full quotients for a compact source

Interpolation yields a full set of coordinate tests on the image
of the continuous section. The integral kernel thus vanishes in
the full lift. This also identifies the actions on all classes.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open MeasureTheory Symplectic Heisenberg QuotientDual StarExact.Decay
open scoped Classical ComplexConjugate
open BMSZ.Howe.CompactSource
attribute [local instance] Two.model_poly CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient StarExact.full_t2 StarExact.full_smul

namespace SchrödingerPair
variable {S A : ClassicalGroup} {E : Type} [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] {π : A.G →* (E →L[ℂ] E)}
variable {P : SchrödingerPair S A}

local instance (n : ℕ) : UniformContinuousConstSMul ℂ (Model n) :=
  ⟨fun c ↦ (c • ContinuousLinearMap.id ℂ (Model n)).uniformContinuous⟩

variable [CompactSpace A.G]
  {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  {σ : A.G →* (V →L[ℂ] V)} {J : Pairing E V}
  {dg : Measure A.G} [dg.IsHaarMeasure]
  {p : Seminorm ℂ (CompletedTensor E (Model P.dim))}
  {q : Seminorm ℂ (CompletedTensor V (Model P.dim))} {c : ℝ}
  (I : MatrixIntegral dg (coefficients π J) (fun g ↦ P.ω.coeff (1,g)) p q c)
  (a : Contragredient P.source π σ J)
include a

set_option maxHeartbeats 600000 in
theorem compact_kernel : I.form.ker = differences P.ω π := by
  have := a.left.poly
  have := a.left.separated
  have := a.left.compact_finite
  let b := Module.finBasis ℂ E
  obtain ⟨j,hj,_,_,he⟩ := P.compact_split a.left dg
  apply le_antisymm
  · intro z hz
    apply (Submodule.Quotient.mk_eq_zero _).mp
    apply hj.injective
    rw [map_zero]
    apply P.test_separates b
    intro i u
    obtain ⟨v,hv⟩ := a.pairing.interpolate ⊤ (b.coord i)
    let L := P.matrixTest b i u
    let T : CompletedTensor E (Model P.dim) →L[ℂ] ℂ :=
      ⟨I.form.flip (pureTensor v u),I.continuous_form.comp (continuous_id.prodMk continuous_const)⟩
    let R := (dg.real Set.univ : ℂ) • (L.comp (j.comp (differences P.ω π).mkQL))
    have hh : T = R := by
      apply CompletedTensor.ext
      intro x w
      change I.form (pureTensor x w) (pureTensor v u) =
        (dg.real Set.univ : ℂ) • L (j ((differences P.ω π).mkQ (pureTensor x w)))
      rw [I.formula,← he]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun k ↦ ?_
      change J (π k x) v * P.ω.coeff (1,k) w u = P.matrixTest b i u _
      rw [hv _ trivial,test_pure]
      rfl
    have hm := DFunLike.congr_fun hh z
    change I.form z (pureTensor v u) = (dg.real Set.univ : ℂ) * L (j ((differences P.ω π).mkQ z)) at hm
    rw [show I.form z = 0 from hz,LinearMap.zero_apply] at hm
    exact (mul_eq_zero.mp hm.symm).resolve_left (Complex.ofReal_ne_zero.mpr measureReal_univ_pos.ne')
  · have := A.native.inv dg
    have : dg.IsMulRightInvariant := by rw [← Measure.inv_eq_self dg]; infer_instance
    obtain ⟨f,_,_,hf,_⟩ := project_input P.ω I
    intro z hz
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change I.form.ker.mkQ z = 0
    rw [← hf,show (differences P.ω π).mkQ z = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hz,
      map_zero]

theorem compact_equiv :
    ∃! e : LiftSpace P.ω π ≃L[ℂ] (CompletedTensor E (Model P.dim) ⧸ I.form.ker),
      (∀ z, e ((differences P.ω π).mkQ z) = I.form.ker.mkQ z) ∧
      ∀ g z, e (full P.ω π g z) = (Symplectic.target P.ω).onQuotient I g (e z) := by
  obtain ⟨e,he,hu⟩ := quotient_identity (compact_kernel I a).symm
  refine ⟨e,⟨he,?_⟩,fun u h ↦ hu u h.1⟩
  intro g z
  obtain ⟨w,rfl⟩ := (differences P.ω π).mkQ_surjective z
  rw [he]
  exact he ((Symplectic.target P.ω).onTensor E g w)

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
