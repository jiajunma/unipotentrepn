import CombUnipotent.Analysis.OpenCellInductionPair
import CombUnipotent.Analysis.OpenCellFrechetPairing

/-!
# Comparing the completed integrals in Construction, Lemma 7.6

The two coefficient identities are only required before integration.
The triple integral and the compact pairing are then identified for pure
tensors, and the comparison extends by density.
-/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open MeasureTheory Frechet

variable {G H X Y Y' E F W U V D : Type*} [Group G] [Group H]
  [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology G] [CompactSpace X]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [PolynormableSpace ℂ U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [AddCommGroup D] [Module ℂ D] [UniformSpace D] [IsUniformAddGroup D]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {σ : G → U →L[ℂ] U}
  {M : Model H Y F W χ ρ} {N : Model H Y' V D χ σ}
  {μ : Measure G} {ν : Measure X} {B : Pairing E U}
  {A : G → Pairing E U} {S : G → Pairing F V}
  {K : Picture M X} {L : Picture N X}

/-- Geometric and representation-theoretic input on the open cell. -/
structure Comparison (K : Picture M X) (L : Picture N X) (μ : Measure G) (ν : Measure X)
    (B : Pairing E U) (A : G → Pairing E U) (S : G → Pairing F V) : Prop where
  quadratic : ∀ g, χ g * χ g = 1
  cont : Continuous fun z : E × U ↦ B z.1 z.2
  left : ∀ w, Continuous fun g ↦ M.δ g w
  right : ∀ w, Continuous fun g ↦ N.δ g w
  invariant : ∀ x y h g, B (ρ (h * g) x) (σ h y) = B (ρ g x) (σ 1 y)
  coeff : ∀ g x y, A g x y = B (ρ g x) (σ 1 y)
  cell : ∀ f v, ∀ᵐ g ∂μ, S g f v = sectionPair χ (K.restrict f) (L.restrict v) μ ν g

namespace Comparison

omit [OpensMeasurableSpace G] [OpensMeasurableSpace X] [SecondCountableTopology G]
  [CompactSpace X] in
theorem compact (c : Comparison K L μ ν B A S) : CompactPair K.ev L.ev B :=
  ⟨K.continuous_ev,L.continuous_ev,c.cont⟩

variable [IsUniformAddGroup E] [CompleteSpace E] [T2Space E]
  [IsUniformAddGroup U] [CompleteSpace U] [T2Space U]
  [PolynormableSpace ℂ W] [CompleteSpace W] [T2Space W]
  [PolynormableSpace ℂ D] [CompleteSpace D] [T2Space D]
  [IsFiniteMeasure ν] [SigmaFinite μ] [MeasurableMul₂ G] [MeasurableInv G]
  [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
  (c : Comparison K L μ ν B A S) (d : Extension μ M) (d' : Extension μ N)
  {r : Seminorm ℂ (CompletedTensor E F)} {s : Seminorm ℂ (CompletedTensor U V)}
  {C : ℝ} (I : MatrixIntegral μ A S r s C)

theorem pure (x : E) (f : F) (y : U) (v : V) :
    (∫ g, A g x y * S g f v ∂μ) =
      c.compact.form ν (d.map (pureTensor x f)) (d'.map (pureTensor y v)) := by
  have h₁ := K.continuous_weighted c.left x f
  have h₂ := L.continuous_weighted c.right y v
  have hm : Continuous (paired χ (K.restrict f) (L.restrict v) (fun x y ↦ B x y)
      (fun g ↦ ρ g x) (fun g ↦ σ g y)) := by
    rw [funext (Frechet.paired_eq χ (K.restrict f) (L.restrict v) (fun g ↦ ρ g x) (fun g ↦ σ g y) B)]
    exact c.cont.comp ((h₁.comp ((continuous_fst.comp continuous_snd).prodMk continuous_fst)).prodMk
      (h₂.comp ((continuous_snd.comp continuous_snd).prodMk continuous_fst)))
  have h := (Frechet.xi_pairing c.quadratic c.cont (c.invariant x y)
    hm.stronglyMeasurable.aestronglyMeasurable (K.dominated d x f) (L.dominated d' y v)
    (c.cell f v)).2.2.2
  simpa only [c.coeff,CompactPair.formula,K.average_eq d,L.average_eq d'] using h

set_option maxHeartbeats 500000 in
/-- Exact equality of the two forms on the whole completed tensor product. -/
theorem completed (z : CompletedTensor E F) (w : CompletedTensor U V) :
    I.form z w = c.compact.form ν (d.map z) (d'.map w) := by
  let Q := c.compact.form ν
  let T : Pairing (CompletedTensor E F) (CompletedTensor U V) := ((Q.comp d.map.toLinearMap).flip.comp d'.map.toLinearMap).flip
  have he : T = I.form := I.unique T (c.compact.continuous_form ν |>.comp
    ((d.map.continuous.comp continuous_fst).prodMk (d'.map.continuous.comp continuous_snd)))
      fun x f y v ↦ (c.pure d d' x f y v).symm
  rw [← he]
  rfl

end Comparison
end BMSZ.Analysis.OpenCell.Induction
