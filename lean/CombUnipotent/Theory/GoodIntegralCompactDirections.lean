import CombUnipotent.Theory.GoodIntegralCompactSeries

/-! # A finite family of compact directions detects the full smoothness class -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology ContDiff
open scoped Classical ComplexConjugate

namespace Directional

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity

attribute [local instance] ClassicalGroup.dk_compact

namespace CompactJet

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {w : E → K} {Z : Set (ℝ → K)}

omit [IsTopologicalGroup K] in
theorem enlarge (h : Extension.Product Z w) {D : Set (ℝ → K)} (e : Z ⊆ D) :
    Extension.Product D w := by
  induction h with
  | unit => exact .unit
  | step _ hd hv a ih => exact .step ih hd (e hv) a

omit [IsTopologicalGroup K] in
theorem finite_word (h : Extension.Product Z w) :
    ∃ D : Set (ℝ → K), D.Finite ∧ D ⊆ Z ∧ Extension.Product D w := by
  induction h with
  | unit => exact ⟨∅,Set.finite_empty,Set.empty_subset _,.unit⟩
  | @step w _ d hd hv a ih =>
    obtain ⟨D,hD,he,hw⟩ := ih
    exact ⟨insert d D,hD.insert d,Set.insert_subset hv he,
      .step (enlarge hw (Set.subset_insert _ _)) hd (Set.mem_insert _ _) a⟩

/-- The finite list may have redundant directions. It is read from the
product chart rather than chosen as a basis of the Lie algebra. -/
def Detects (D : Set (ℝ → K)) : Prop :=
  D.Finite ∧ (∀ d ∈ D, Direction d) ∧
    Extension.smooth D = Extension.smooth {d | Direction d}

theorem finite_frame [CompleteSpace E] {B : Type} [NormedRing B]
    [NormedAlgebra ℝ B] [CompleteSpace B]
    {R : K →* B} (h : Continuous R) (hw : Extension.Product {d | Direction d} w)
    (m : Extension.MatrixFrame R w) : ∃ D : Set (ℝ → K), Detects D := by
  obtain ⟨D,hD,he,hd⟩ := finite_word hw
  have ht : ∀ d : ℝ → K, Direction d → ContDiff ℝ ∞ (R ∘ d) :=
    fun _ e ↦ line_regular h e
  refine ⟨D,hD,fun d h ↦ he h,?_⟩
  rw [Extension.smooth_eq_ordinary hd m h (fun _ e ↦ he e) (fun d e ↦ ht d (he e)),
    Extension.smooth_eq_ordinary hw m h (fun _ e ↦ e) ht]

end CompactJet

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}

theorem compact_directions (u : F.Coordinates k) :
    ∃ D : Set (ℝ → R.native.K), CompactJet.Detects D := by
  let p := u.frame.native
  have hd := (F.d k).defining u.C₀ u.C₃ (F.phase k)
  obtain ⟨v,hv,⟨hv'⟩⟩ := p.forms.compact_chart p.space p.form p.splitCoordinates.image
    u.C₃.cont continuous_subtypeVal (hd.finite.preimage Subtype.val_injective.injOn)
    p.splitCoordinates.orthogonal
  have := FiniteDimensional.completeSpace ℝ ↥(p.forms.compactTangent p.space)
  exact CompactJet.finite_frame (R := (NativeCoordinates.action u.sum).comp R.native.K.subtype)
    (u.C₃.cont.comp continuous_subtypeVal) hv hv'

end Directional

end BMSZ.Theory.GoodIntegral
