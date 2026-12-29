import CombUnipotent.Howe.HilbertDomain

/-!
# Weak and strong compact derivatives give the same domain

Only the restriction of the bounded action to the maximal compact
subgroup needs to preserve the inner product.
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

open CompactJet

include m

theorem direction {p : ℝ → S.G} (hp : Direction p) {T : E →L[ℂ] E}
    (hT : ∀ x, Tendsto (delta (fun t ↦ π (p t) x)) atTop (𝓝 (T x))) (x : E) (t : ℝ) :
    HasDerivAt (fun s ↦ U (p s) (j x)) (U (p t) (j (T x))) t := by
  simp only [m.extension _ _]
  exact embedded_direction m.smooth m.dense hp hT x t

theorem direction_zero {p : ℝ → S.G} (hp : Direction p) {T : E →L[ℂ] E}
    (hT : ∀ x, Tendsto (delta (fun t ↦ π (p t) x)) atTop (𝓝 (T x))) (x : E) :
    HasDerivAt (fun s ↦ U (p s) (j x)) (j (T x)) 0 := by
  have h := m.direction hp hT x 0
  rw [hp.zero,map_one] at h
  exact h

theorem axis (i : CompactIndex S.space) (x : E) :
    HasDerivAt (fun t ↦ U (axes d A i t) (j x)) (j (Sobolev.generator d A w i x)) 0 :=
  m.direction_zero (axes_direction d A i) (axis_delta A w m.smooth i) x

theorem mixed_iff {z : List (CompactIndex S.space) → Q} :
    Mixed U (axes d A) z ↔ z ∈ domain j (Sobolev.generator d A w) := by
  constructor
  · intro h i l x
    have hi := (m.axis A w i x).inner ℂ (h i l)
    have he (t) (y u : Q) : ⟪U (axes d A i t) y,U (axes d A i t) u⟫_ℂ = ⟪y,u⟫_ℂ :=
      m.isometric (compactLine d A i t) y u
    simp only [he,(axes_direction d A i).zero,map_one] at hi
    exact eq_neg_of_add_eq_zero_left (hi.unique (hasDerivAt_const (0 : ℝ) _))
  intro h
  obtain ⟨x,rfl,_⟩ := m.weak_unique A w h
  exact fun i l ↦ m.axis A w i (op (Sobolev.generator d A w) l x)

theorem unique_jet {z : List (CompactIndex S.space) → Q} (hz : Mixed U (axes d A) z) :
    ∃! x, jet j (Sobolev.generator d A w) x = z :=
  m.weak_unique A w ((m.mixed_iff A w).mp hz)

theorem vector_iff (y : Q) : SmoothVector U (axes d A) y ↔ y ∈ Set.range j := by
  let w := m.smooth.toSmoothModerate.weakAction
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨x,rfl,_⟩ := m.unique_jet A w hz
    exact ⟨x,rfl⟩
  rintro ⟨x,rfl⟩
  exact ⟨_,(m.mixed_iff A w).mpr (jet_mem _ _ (m.skew A w) x),rfl⟩

end BMSZ.Howe.HilbertOrbit.Model
