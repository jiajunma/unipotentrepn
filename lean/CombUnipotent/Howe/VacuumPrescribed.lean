import CombUnipotent.Howe.VacuumIntegral
import CombUnipotent.Analysis.NativePrescribedDual

/-!
# The vacuum test for every prescribed contragredient

Use the dimension inequality of JAMS 6.15 and the same overconvergence
hypothesis. The positive form is constructed on the given quotient.
A compact finite vector belongs to the common domain for every such
realization of the dual.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open MeasureTheory RootDensity Symplectic Heisenberg Heisenberg.TensorIdentification QuotientDual
open BMSZ.Analysis.Positive Symplectic.Two ActualMargins
open BMSZ.Analysis.SectionTen.Moment Cycle.Stabilizer.FamilyBounds Bar

attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right

variable {S A : ClassicalGroup} {P : SchrödingerPair S A}
  {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (V →L[ℂ] V)} {J : Pairing E V}
  {dg : Measure A.G} [dg.IsHaarMeasure]
  {p : Seminorm ℂ (CompletedTensor E (Model P.dim))}
  {q : Seminorm ℂ (CompletedTensor V (Model P.dim))} {c : ℝ}
  (I : MatrixIntegral dg (coefficients π J) (fun g ↦ P.ω.coeff (1,g)) p q c)
  (b : Contragredient P.source π σ J)
  (hs : A.sig.kind.nu A.sig.dim + A.sig.kind.extra ≤ S.sig.dim)
  (h : ∃ F, UnitaryForm (fun g ↦ π g) F) (ho : Overconvergent S A π J)
  (s : Positive.Irreducible (fun g ↦ (π g).toLinearMap))
  {x : E} (hx : x ≠ 0) (hk : ∀ k : A.native.K, π k.val⁻¹ x = P.sourceCharacter k • x)

include b hk in
theorem vacuum_matching {F : Form E} (U : UnitaryForm (fun g ↦ π g) F) :
    ∃ w : Matching.domain F J, Matching.first F J w = x := by
  have ht : FiniteOrbit A.native.K.subtype π x := by
    apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {x})
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨P.sourceCharacter k⁻¹,?_⟩
    simpa using (hk k⁻¹).symm
  have a := b.left.unitary_dual U
  have := a.right.poly
  obtain ⟨v,hv⟩ := b.pairing.match_seed a.pairing b.left.admissible
    b.right.toSmoothModerate.compact_forward (toBar x)
    (finite_reproduced A.dk A.native.K.subtype (conjugateAction π) (toBar x)
      ((a.right.strong _).comp continuous_subtypeVal) ht.conjugate)
  exact ⟨⟨(x,toBar v),fun y ↦ (hv y).symm⟩,rfl⟩

include b hs h ho s

theorem vacuum_simple (m : P.HasVacuumType π)
    [Nontrivial (CompletedTensor E (Model P.dim) ⧸ I.form.ker)] :
    Positive.Irreducible (fun g ↦ ((Symplectic.target P.ω).onQuotient I g).toLinearMap) := by
  obtain ⟨K,hK⟩ := P.unitary_prescribed_dual I b hs h ho
  exact m.positive b.left s (integral_joint I) hK

include hx hk in
theorem vacuum_prescribed :
    ∃ F, UnitaryForm (fun g ↦ π g) F ∧
      (Nontrivial (CompletedTensor E (Model P.dim) ⧸ I.form.ker) ↔
        0 < (∫ g, F x (π g x) *
          P.ω.coeff (1,g) (Vacuum.vector P.dim) (bar (Vacuum.vector P.dim)) ∂dg).re) ∧
      (Nontrivial (CompletedTensor E (Model P.dim) ⧸ I.form.ker) →
        Positive.Irreducible (fun g ↦ ((Symplectic.target P.ω).onQuotient I g).toLinearMap)) := by
  obtain ⟨F,U,K,hK,he⟩ := P.unitary_matching_form I b hs h ho
  refine ⟨F,U,?_,fun _ ↦ vacuum_simple I b hs h ho s ⟨x,hx,hk⟩⟩
  obtain ⟨w,hw⟩ := vacuum_matching b hk U
  let e := Vacuum.vector P.dim
  have eq := he (pureTensor w e) (pureTensor w e)
  rw [Matching.tensor_pure,hw,CompletedTensor.conjMap_pure,I.formula] at eq
  have hv : K (I.form.ker.mkQ (pureTensor x e)) (I.form.ker.mkQ (pureTensor x e)) =
      ∫ g, F x (π g x) * P.ω.coeff (1,g) e (bar e) ∂dg := by
    refine eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_))
    change J (π g x) (Matching.second F J w) * P.ω.coeff (1,g) e (bar e) = _
    rw [← Matching.represents,hw]
  rw [integral_vacuum I b.left s hx hk,← hv]
  exact ⟨hK.positive _,fun h' h₀ ↦ by simp [e,h₀] at h'⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
