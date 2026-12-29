import CombUnipotent.Howe.CompactJetRange
import CombUnipotent.Theory.GoodSobolevStrong

/-!
# Strong orbit derivatives in any Hilbert realization

The continuous infinitesimal operators on the smooth model give
strong Hilbert derivatives at every time on each real direction.
The embedding here may be any completion of the given form.
-/

noncomputable section
namespace BMSZ.Howe.CompactJet
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Analysis.StarExact.Decay Theory.GoodSobolev Filter Topology
open scoped Classical InnerProductSpace ComplexConjugate
open Theta Analysis.OpenCell.Closure Theory.GoodIntegral.Generation Theory.GoodOscillator

variable {S : ClassicalGroup} {d : S.CoverData} (A : CartanAxes S.space S.sig)
  {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  {π : S.G →* (E →L[ℂ] E)} (w : WeakAction (S := S) π)
  (a : CasselmanWallach d π)
variable {H : Form E} (j : UnitaryForm.Space H) (u : UnitaryForm (fun g ↦ π g) H)

def bridge (a : CasselmanWallach d π) (j : UnitaryForm.Space H)
    (u : UnitaryForm (fun g ↦ π g) H) : Analysis.Positive.Bridge S.G E j.H where
  embed := j.embed
  dense := j.dense
  op := UnitaryForm.equivalence π
  one x := by change π 1 x = x; rw [map_one]; rfl
  mul g k x := by change π (g*k) x = _; rw [map_mul]; rfl
  norm := Sobolev.embedding_unitary j u
  cont := fun x ↦ (j.continuous u).comp (a.strong x)

theorem bridge_space : bridge a u.space u = u.bridge a.strong := rfl

theorem bridge_eq (g : S.G) (x : E) :
    (bridge a j u).act g (j.embed x) = j.embed (π g x) :=
  (bridge a j u).act_eq g x

variable {p : ℝ → S.G} (hp : Direction p) {T : E →L[ℂ] E}
  (hT : ∀ x, Tendsto (delta (fun t ↦ π (p t) x)) atTop (𝓝 (T x)))

include hp hT in
theorem strong_embedded (x : E) (t : ℝ) :
    HasDerivAt (fun s ↦ (bridge a j u).act (p s) (j.embed x))
      ((bridge a j u).act (p t) (j.embed (T x))) t := by
  simp only [bridge_eq]
  refine Theory.GoodSobolev.strong j.dense
    ((j.continuous u).comp ((a.strong (T x)).comp hp.cont)) ?_ t
  intro y r
  exact direction_derivative hp (Sobolev.weak_directions a _ hp) hT x
    ((innerSL ℂ (j.embed y)).comp (Sobolev.embedding j u)) r

include hp hT in
theorem derivative_zero (x : E) :
    HasDerivAt (fun t ↦ (bridge a j u).act (p t) (j.embed x)) (j.embed (T x)) 0 := by
  have h := strong_embedded a j u hp hT x 0
  rw [hp.zero,map_one] at h
  exact h

theorem axis_derivative (i : CompactIndex S.space) (x : E) :
    HasDerivAt (fun t ↦ (bridge a j u).act (compactLine d A i t) (j.embed x))
      (j.embed (Sobolev.generator d A w i x)) 0 := by
  let p := S.native.K.subtype ∘ compactLine d A i
  have h := line_direction d A i
  have hp : Direction p := ⟨continuous_subtypeVal.comp h.cont,congrArg Subtype.val h.zero,
    fun s t ↦ congrArg Subtype.val (h.add s t)⟩
  exact derivative_zero a j u hp (axis_delta A w a i) x

end BMSZ.Howe.CompactJet
