import CombUnipotent.Analysis.ThetaCompactDual
import CombUnipotent.Analysis.NativePrescribedDual
import CombUnipotent.Analysis.IntegralTenMetricUnique

/-!
# Prescribing the invariant form on a simple source

The proof of JAMS 6.15 produces a source form with a diagonal
majorant. For an irreducible source the same type of majorant
holds for each continuous invariant positive form.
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

open Heisenberg.TensorIdentification BMSZ.Analysis.Positive RootDensity Symplectic.Two ActualMargins

theorem Contragredient.prescribed_diagonal {d : A.CoverData} [Nontrivial E]
    (b : Contragredient d π σ J) (dg : Measure A.G) [dg.IsHaarMeasure]
    (s : Positive.Irreducible (fun g ↦ (π g).toLinearMap))
    (hs : A.sig.kind.nu A.sig.dim + A.sig.kind.extra ≤ S.sig.dim)
    (ho : Overconvergent S A π J) {F : Form E} (h : UnitaryForm (fun g ↦ π g) F) :
    DiagonalBound dg (A.decay S.sig.dim) π J F := by
  obtain ⟨B,hB,C,p,hC,hp,hd⟩ := b.unitary_diagonal dg S hs ⟨F,h⟩ ho
  obtain ⟨z,hz,he⟩ := Metric.proportional hB h (inferInstanceAs (Nontrivial E))
    b.left.admissible (fun x ↦ (b.left.strong x).comp continuous_subtypeVal.inv)
    A.native.separates s
  refine ⟨‖z‖*C,p,mul_nonneg (norm_nonneg _) hC,hp,?_⟩
  intro x v hv
  obtain ⟨hi,hb⟩ := hd x (z⁻¹ • v) (fun y ↦ by
    rw [map_smul,← hv,he,smul_eq_mul,inv_mul_cancel_left₀ hz])
  have eq : (fun g ↦ A.decay S.sig.dim g * absCoeff π F x g) =
      fun g ↦ ‖z‖ * (A.decay S.sig.dim g * absCoeff π B x g) := by
    funext g
    simp only [absCoeff,he,norm_mul,mul_left_comm]
  change Integrable (fun g ↦ A.decay S.sig.dim g * absCoeff π F x g) dg ∧ _
  rw [eq,integral_const_mul,mul_assoc]
  exact ⟨hi.const_mul _,mul_le_mul_of_nonneg_left hb (norm_nonneg _)⟩

namespace SchrödingerPair

variable {P : SchrödingerPair S A}
  {dg dg' : Measure A.G} [dg.IsHaarMeasure] [dg'.IsHaarMeasure]
  {p p' : Seminorm ℂ (CompletedTensor E (Model P.dim))}
  {q : Seminorm ℂ (CompletedTensor V (Model P.dim))}
  {q' : Seminorm ℂ (CompletedTensor W (Model P.dim))} {c c' : ℝ}
  (I : MatrixIntegral dg (coefficients π J) (fun g ↦ P.ω.coeff (1,g)) p q c)
  (I' : MatrixIntegral dg' (coefficients π J') (fun g ↦ P.ω.coeff (1,g)) p' q' c')
  (b : Contragredient P.source π σ J) (b' : Contragredient P.source π τ J')

variable [Nontrivial E] (s : Positive.Irreducible (fun g ↦ (π g).toLinearMap))
  (hs : A.sig.kind.nu A.sig.dim + A.sig.kind.extra ≤ S.sig.dim)
  (ho : Overconvergent S A π J) {F : Form E} (h : UnitaryForm (fun g ↦ π g) F)

include b s hs ho h

theorem prescribed_matching :
    ∃ K, UnitaryForm (fun t ↦ (Symplectic.target P.ω).onQuotient I t) K ∧ ∀ u v,
      K (I.form.ker.mkQ (Matching.tensor F J (Model P.dim) u))
        (I.form.ker.mkQ (Matching.tensor F J (Model P.dim) v)) =
      I.form (Matching.tensor F J (Model P.dim) v)
        (CompletedTensor.conjMap (Matching.second F J) conjugation u) := by
  have := b.left.poly
  have hb := b.prescribed_diagonal dg s hs ho h
  obtain ⟨r,hr,hm⟩ := P.oscillator_diagonal
  have hd := Matching.pure_majorant I hb (a := conjugation) hr hm
  exact Matching.descend_lift b.pairing h I (b.first_dense h) (b.second_dense h)
    hd (P.positive_matching I b hs ho h)

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
