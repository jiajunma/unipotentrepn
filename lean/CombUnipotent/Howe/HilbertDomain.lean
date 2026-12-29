import CombUnipotent.Howe.HilbertInputs
import CombUnipotent.Howe.HilbertModel

/-!
# The weak domain in either Hilbert model

The finite projections make actual jets dense. The compact comparison
makes the jet map a closed embedding, with continuous inverse on
the entire weak domain.
-/

noncomputable section
namespace BMSZ.Howe.HilbertOrbit.Model
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Analysis.OpenCell.Closure Filter Topology RallisRange.SourceNorms
open Analysis.StarExact.Decay Theory.GoodSobolev
open Theta Theory.GoodIntegral.Generation Theory.GoodOscillator
open scoped Classical InnerProductSpace ComplexConjugate

variable {S : ClassicalGroup} {d : S.CoverData}
  {E Q : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  {π : S.G →* (E →L[ℂ] E)} {j : E →L[ℂ] Q}
  {U : S.G →* (Q →L[ℂ] Q)}
  (m : Model d π j U) (A : CartanAxes S.space S.sig) (w : WeakAction (S := S) π)

include m

omit [CompleteSpace Q] in
theorem by_op (p : Seminorm ℂ E) (hp : Continuous p) :
    Sobolev.Dominated (fun T ↦ T ∈ Set.range (op (Sobolev.generator d A w)))
      (fun x ↦ ‖j x‖) p := by
  obtain ⟨r,hr⟩ := m.controlled
  have hf : HasForm r.p := hr.symm ▸ normA_form j
  have hi : ∀ x, r.p x = 0 → x = 0 := hr.symm ▸ m.separates
  have hg : LocalGrowth d π r.p := hr.symm ▸ m.growth
  have hk : ∀ (k : S.native.K) x, r.p (π k.val x) = r.p x := hr.symm ▸ m.compact
  have h := compact_word_bound A w m.smooth r hf hi hg hk p hp
  rw [hr] at h
  exact h

omit [CompleteSpace Q] in
theorem inducing : Topology.IsInducing (jet j (Sobolev.generator d A w)) := by
  have := m.smooth.poly
  exact CompactJet.jet_inducing _ _ (m.by_op A w)

theorem range_eq_domain :
    Set.range (jet j (Sobolev.generator d A w)) = domain j (Sobolev.generator d A w) := by
  have := m.smooth.poly
  have h := m.smooth.complete
  rw [IsUniformAddGroup.rightUniformSpace_eq] at h
  rw [← (CompactJet.jet_closed _ _ (m.by_op A w)).closure_eq]
  exact finite_jet_closure A w m.smooth m.dense (m.skew A w)

theorem weak_unique {z : List (CompactIndex S.space) → Q}
    (hz : z ∈ domain j (Sobolev.generator d A w)) :
    ∃! x, jet j (Sobolev.generator d A w) x = z := by
  obtain ⟨x,rfl⟩ := (show z ∈ Set.range (jet j (Sobolev.generator d A w)) by
    rw [m.range_eq_domain A w]
    exact hz)
  exact ⟨x,rfl,fun _ he ↦ m.injective (congrFun he [])⟩

theorem bijective :
    Function.Bijective (restrict j (Sobolev.generator d A w) (m.skew A w)) := by
  apply Theory.GoodSobolev.bijective _ _ _ m.dense m.injective
  intro z hz
  obtain ⟨x,rfl,_⟩ := m.weak_unique A w hz
  exact ⟨x,rfl⟩

def weakEquiv : E ≃L[ℂ] domain j (Sobolev.generator d A w) :=
  let J := restrict j (Sobolev.generator d A w) (m.skew A w)
  let e := LinearEquiv.ofBijective J.toLinearMap (m.bijective A w)
  { toLinearEquiv := e
    continuous_toFun := J.continuous
    continuous_invFun := by
      apply (m.inducing A w).continuous_iff.mpr
      have he : (jet j (Sobolev.generator d A w)) ∘ e.invFun = Subtype.val :=
        funext fun z ↦ congrArg Subtype.val (e.apply_symm_apply z)
      rw [he]
      exact continuous_subtypeVal }

theorem weakEquiv_apply (x : E) :
    (m.weakEquiv A w x).val = jet j (Sobolev.generator d A w) x := rfl

end BMSZ.Howe.HilbertOrbit.Model
