import CombUnipotent.Analysis.ThetaWord
import CombUnipotent.Analysis.ThetaEvaluation

/-!
# Nonvanishing tests independent of the two prescribed realizations

Fix a nonzero compact finite source vector and an invariant inner
product. In the range of JAMS 6.15 the existence of one strictly
positive diagonal coefficient on a creation word is equivalent to
nonvanishing of the integral lift, with no degree-zero hypothesis.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup

open MeasureTheory Measure QuotientDual Symplectic Heisenberg
attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right

variable {S A : ClassicalGroup}
  {E V W : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (V →L[ℂ] V)} {τ : A.G →* (W →L[ℂ] W)}
  {J : Pairing E V} {J' : Pairing E W}

open BMSZ.Analysis.Positive RootDensity Symplectic.Two ActualMargins
open Heisenberg.TensorIdentification Theory.GoodIntegral.OscillatorChoice.Rallis.Ladder

namespace SchrödingerPair

variable {P : SchrödingerPair S A}
  {dg dg' : Measure A.G} [dg.IsHaarMeasure] [dg'.IsHaarMeasure]
  {p p' : Seminorm ℂ (CompletedTensor E (Model P.dim))}
  {q : Seminorm ℂ (CompletedTensor V (Model P.dim))}
  {q' : Seminorm ℂ (CompletedTensor W (Model P.dim))} {c c' : ℝ}
  (I : MatrixIntegral dg (coefficients π J) (fun g ↦ P.ω.coeff (1,g)) p q c)
  (I' : MatrixIntegral dg' (coefficients π J') (fun g ↦ P.ω.coeff (1,g)) p' q' c')
  (b : Contragredient P.source π σ J) (b' : Contragredient P.source π τ J')

variable {F : Form E} (h : UnitaryForm (fun g ↦ π g) F) {x : E}

omit [dg.IsHaarMeasure] in
include I b h in
theorem integral_absolute (hx : FiniteOrbit A.native.K.subtype π x) (y : E) (u v : Model P.dim) :
    Integrable (fun g ↦ F x (π g y) * P.ω.coeff (1,g) v (bar u)) dg := by
  obtain ⟨w,hw⟩ := matching_finite h b hx
  have hi := I.absolute (pureTensor y v) (pureTensor (Matching.second F J w) (bar u))
  apply hi.congr
  refine Filter.Eventually.of_forall fun g ↦ ?_
  dsimp only
  rw [I.pure]
  change J (π g y) (Matching.second F J w) * P.ω.coeff (1,g) v (bar u) = _
  rw [← Matching.represents,hw]

variable [Nontrivial E] (s : Positive.Irreducible (fun g ↦ (π g).toLinearMap))
  (hs : A.sig.kind.nu A.sig.dim + A.sig.kind.extra ≤ S.sig.dim)
  (ho : Overconvergent S A π J)

include b b' h s hs ho

theorem integral_diagonal_iff (hf : FiniteOrbit A.native.K.subtype π x) (u : Model P.dim) :
    I'.form.ker.mkQ (pureTensor x u) ≠ 0 ↔
      0 < (∫ g, F x (π g x) * P.ω.coeff (1,g) u (bar u) ∂dg').re := by
  obtain ⟨K,hK,he⟩ := integral_change_evaluation I' b b' s hs ho h
  rw [← he x hf x u u]
  exact ⟨hK.positive _,fun h' hz ↦ by simp [hz] at h'⟩

theorem integral_word_iff (hx : x ≠ 0) (hf : FiniteOrbit A.native.K.subtype π x) :
    Nontrivial (CompletedTensor E (Model P.dim) ⧸ I'.form.ker) ↔
      ∃ (d : ℕ) (i : Fin d → Fin P.dim),
        0 < (∫ g, F x (π g x) * P.ω.coeff (1,g) (word P.dim d i)
          (bar (word P.dim d i)) ∂dg').re := by
  rw [integral_word b.left s hx I']
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ integral_diagonal_iff I' b b' h s hs ho hf _

theorem integral_vacuum_iff (hx : x ≠ 0)
    (hk : ∀ k : A.native.K, π k.val⁻¹ x = P.sourceCharacter k • x) :
    Nontrivial (CompletedTensor E (Model P.dim) ⧸ I'.form.ker) ↔
      0 < (∫ g, F x (π g x) * P.ω.coeff (1,g)
        (Vacuum.vector P.dim) (bar (Vacuum.vector P.dim)) ∂dg').re := by
  have ht : FiniteOrbit A.native.K.subtype π x := by
    apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {x})
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨P.sourceCharacter k⁻¹,?_⟩
    simpa using (hk k⁻¹).symm
  exact (integral_vacuum I' b.left s hx hk).trans (integral_diagonal_iff I' b b' h s hs ho ht _)

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
