import CombUnipotent.Analysis.NativeSphericalMean

/-! # Uniform diagonal integral estimates for a given pairing -/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory

variable {G E V : Type} [Group G] [MeasurableSpace G]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [AddCommGroup V] [Module ℂ V]

/-- The estimate is uniform in the vector in the opposite representation.
Only vectors represented by the given pairing have to be tested. -/
def DiagonalBound (dg : Measure G) (Z : G → ℝ)
    (π : G →* (E →L[ℂ] E)) (J : Pairing E V) (A : Form E) : Prop :=
  ∃ (C : ℝ) (p : Seminorm ℂ E), 0 ≤ C ∧ Continuous p ∧
    ∀ (x : E) (v : V), (∀ y, A x y = J y v) →
      Integrable (fun g ↦ Z g * absCoeff π A x g) dg ∧
      (∫ g, Z g * absCoeff π A x g ∂dg) ≤ C * (p x)^2

variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [BorelSpace G]
  {dg : Measure G} [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
  {K : Subgroup G} [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [SecondCountableTopology K] {dk : Measure K} [dk.IsHaarMeasure]
  [IsProbabilityMeasure dk] [dk.IsInvInvariant]
  [IsTopologicalAddGroup E] {π : G →* (E →L[ℂ] E)} {J : Pairing E V} {A : Form E}

theorem UnitaryForm.diagonalBound (U : UnitaryForm (fun g ↦ π g) A)
    (hπ : ∀ x, Continuous fun g ↦ π g x) {B Z : G → ℝ} (M : MeanMajorant dk B)
    (hZ : Continuous Z) (hZp : ∀ g, 0 ≤ Z g)
    (hK : ∀ g (s : K × K), Z (compactPair g s) = Z g)
    (hi : Integrable (fun g ↦ Z g * B g) dg)
    (h : ∀ x v, ∃ c : ℝ, ∀ g, ‖J (π g x) v‖ ≤ c * B g) :
    DiagonalBound dg Z π J A := by
  let D := U.space
  let p := (normSeminorm ℂ D.H).comp D.embed
  have hp : Continuous p := (D.continuous U).norm
  refine ⟨_,p,integral_nonneg (μ := dg) (fun g ↦ mul_nonneg (hZp g) (M.pos g).le),
    hp, fun x v hx ↦ ?_⟩
  obtain ⟨c,hc⟩ := h x v
  have hb (g) : absCoeff π A x g ≤ c * B g := by rw [absCoeff, hx]; exact hc g
  constructor
  · refine (hi.const_mul c).mono' (hZ.mul (absCoeff_cont U hπ x)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g ↦ ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ Z g * absCoeff π A x g from mul_nonneg (hZp _) (norm_nonneg _)), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hb g) (hZp g)
  have hn : (p x)^2 = (A x x).re := D.norm x
  rw [hn, mul_comm]
  exact U.radial_bound hπ M hZ hZp hK hi x hb

end BMSZ.Analysis.Positive

namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open MeasureTheory BMSZ.Analysis.Positive Positive.ClassicalRoots QuotientDual
attribute [local instance] dk_compact dk_count

variable (A : ClassicalGroup) {E V : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V} {F : Form E}

/-- This includes a zero exponent whenever the dimension inequality is strict. -/
theorem nonpositive_diagonal (dg : Measure A.G) [dg.IsHaarMeasure]
    (U : UnitaryForm (fun g ↦ π g) F) (hπ : ∀ x, Continuous fun g ↦ π g x)
    {μ N : ℝ} (hμ : μ ≤ 0) (hm : A.sig.kind.nu A.sig.dim - N < μ)
    (h : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J) :
    DiagonalBound dg (A.decay N) π J F := by
  have := A.native.localG
  have := A.native.inv dg
  have : dg.IsMulRightInvariant := by rw [← Measure.inv_eq_self dg]; infer_instance
  have := compact_right (probability A.native.K)
  have := inversion (probability A.native.K)
  obtain ⟨η,hη,he⟩ := exists_between hm
  obtain ⟨C,hC,hB⟩ := A.damped_mean (he.le.trans hμ)
  obtain ⟨D,p,q,_,_,_,hb⟩ := A.spend h he
  have hi := A.decay_damped dg (η := η) (N := N) (by linarith)
  apply U.diagonalBound hπ hB (A.decay_cont N) (fun _ ↦ (A.decay_pos _ _).le)
    (fun g s ↦ A.decay_compact N s.1 s.2 g)
  · simpa only [mul_left_comm C] using hi.const_mul C
  intro x v
  refine ⟨D * p x * q v / C, fun g ↦ (hb g x v).trans_eq ?_⟩
  rw [← mul_assoc, div_mul_cancel₀ _ hC.ne']

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
