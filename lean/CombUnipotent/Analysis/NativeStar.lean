import CombUnipotent.Analysis.NativeRadial
import CombUnipotent.Analysis.IntegralFockBlockSystem
import CombUnipotent.Analysis.SharpEmbedding
import CombUnipotent.Analysis.QuotientDualEndpoints

/-!
# The restriction and star integral of JAMS Section 7

The block embedding is defined before choosing a middle group. This includes
the inclusions between the even and odd orthogonal groups.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Block
open MeasureTheory RootDensity Polar Weights ActualExtension Symplectic
open QuotientDual RadialPolynomial

def standardBlock (a u r : Signature) (h : Ambient a u r) :
    System (standardGroup a) (standardGroup u) (standardGroup r) :=
  Classical.choice (System.nonempty (standardGroup_cover a) (standardGroup_cover u)
    (standardGroup_cover r) (by simpa using h))

namespace System
variable {A U R : ClassicalGroup} (B : System A U R)

/-- Recover all coordinates from the traces on the two orthogonal blocks. -/
theorem coord_embed (x : A.G) : R.native.coord (B.j x) =
    embed B.signature.rank (A.native.coord x) := by
  have hr := R.matrix.coord_ordered R.sig R.native.matched.fits (R.native.cover.proj (B.j x))
  change Antitone (R.native.coord (B.j x)) ∧ (∀ i, 0 ≤ R.native.coord (B.j x) i) at hr
  have ht := B.signature.chamber
    (A.matrix.coord_chamber A.sig A.native.matched.fits (A.native.cover.proj x))
  apply moments_injective (c := R.sig.copies) (z := R.sig.zeroWeights)
    (by rcases R.sig.copies_cases with h | h <;> omega) hr.1 _ hr.2
  · intro i
    unfold embed ActualExtension.extend unsigned
    split <;> simp
  · funext k
    have he := B.diagonal x 1
    rw [map_one, mul_one, map_one] at he
    rw [Sharp.ambient_moments B.signature, ← Sharp.coord_moments, ← Sharp.coord_moments]
    exact Sharp.gram_trace B.space he k
  · intro i j hij
    rcases hij.eq_or_lt with h | h
    · rw [h]
    · exact (le_abs_self _).trans (ht.1 i j h)

theorem polarPsi_eq (x : A.G) : R.polarPsi (B.j x) = A.polarPsi x := by
  rw [polarPsi, B.coord_embed, B.signature.psi, polarPsi]

/-- The polynomial witness in Definition 6.5 lives on the smaller group. -/
theorem lemma_7_1 :
    BoundedOn A.native.geometry A.sig.kind.mult U.sig.dim A.native.profile
      (R.native.spherical ∘ B.j) := by
  apply (definition_6_5 A.native.geometry (fun t ↦ (A.native.hc.pos t).le) _).mpr
  refine ⟨_, ActualExtension.lemma_7_1 B.signature A.native.hc R.native.hc, fun x ↦ ?_⟩
  simp only [Function.comp_apply, ← B.coord_embed, R.native.identify, le_refl]

variable {E F V W : Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  {π : A.G →* (E →L[ℂ] E)} {ρ : R.G →* (F →L[ℂ] F)}
  {J : Pairing E V} {L : Pairing F W} (dg : Measure A.G) [dg.IsHaarMeasure]
  (hπ : ∀ x, Continuous fun g ↦ π g x) (hρ : ∀ y, Continuous fun g ↦ ρ g y)
  (hc : ConvergentPair A.native.geometry R.native.geometry A.sig.kind.mult U.sig.dim
    A.native.profile R.native.profile π J ρ L)

include hπ hρ hc

/-- Definition 7.2 gives an absolutely convergent form on the completed
projective tensors for the reversed first summand and the ambient group. -/
theorem star :
    ∃ p q c, 0 ≤ c ∧ Nonempty (MatrixIntegral dg (coefficients π J)
      (fun g ↦ coefficients ρ L (B.j g)) p q c) := by
  obtain ⟨μ, η, h, ha, hr⟩ := hc
  rw [← B.signature.mult] at hr
  obtain ⟨v, p, r, _, hv, hp, hr', h₁⟩ := ha.control A.native.hc.pos
  obtain ⟨w, q, s, _, hw, hq, hs, h₂⟩ := hr.control R.native.hc.pos
  let T := A.native.haar dg
  refine ⟨_, _, ActualExtension.lemma_7_3 B.signature T.cartan
    (A.sig.restrictedDensity T.subset T.pos) A.native.hc R.native.hc
    A.continuous.measurable hv hw h hp hq hr' hs h₁ ?_ ?_⟩
  · intro g y z
    change ‖L (ρ (B.j g) y) z‖ ≤ q y * s z * w (embed B.signature.rank (A.native.coord g))
    rw [← B.coord_embed]
    exact h₂ (B.j g) y z
  · intro x y u z
    exact (((pairing ha).comp ((hπ x).prodMk continuous_const)).mul
      ((pairing hr).comp (((hρ y).comp B.cont_j).prodMk continuous_const))).aestronglyMeasurable

/-- JAMS (7.3) and (7.4), including multilinearity via a single continuous
bilinear form evaluated on two pure tensors. -/
theorem lemma_7_3 :
    (∀ x y u v, Integrable (fun g ↦ J (π g x) u * L (ρ (B.j g) y) v) dg) ∧
    Continuous (fun z : (E × F) × V × W ↦
      ∫ g, J (π g z.1.1) z.2.1 * L (ρ (B.j g) z.1.2) z.2.2 ∂dg) ∧
    ∃ D : Pairing (CompletedTensor E F) (CompletedTensor V W),
      Continuous (fun z : CompletedTensor E F × CompletedTensor V W ↦ D z.1 z.2) ∧
      ∀ x y u v, D (pureTensor x y) (pureTensor u v) =
        ∫ g, J (π g x) u * L (ρ (B.j g) y) v ∂dg := by
  obtain ⟨_, _, _, _, ⟨I⟩⟩ := B.star dg hπ hρ hc
  exact ⟨I.integrable, I.continuous_four, I.form, I.continuous_form, I.formula⟩

end System
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Block
