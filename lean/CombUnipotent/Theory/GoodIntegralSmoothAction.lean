import CombUnipotent.Theory.GoodIntegralFrameK
import CombUnipotent.Theory.GoodIntegralGroupValues

/-! # Automatic first derivatives on the full induced scalar representation -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace Directional

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity

attribute [local instance] ClassicalGroup.dk_compact

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections R}

open ContDiff

variable (S : ScalarSection u ψ L)
  (C : CompactCoordinates R.native.K)
  (m : Multiplication u.frame.native.large R.native.K.subtype)

include u in
set_option maxHeartbeats 900000 in
theorem compact_exists :
    ∃ C : CompactCoordinates R.native.K, Extension.Product {d | Direction d} C.u := by
  let p := u.frame.native
  have hd := (F.d k).defining u.C₀ u.C₃ (F.phase k)
  obtain ⟨v,hv,⟨hv'⟩⟩ := p.forms.compact_chart p.space p.form p.splitCoordinates.image
    u.C₃.cont continuous_subtypeVal (hd.finite.preimage Subtype.val_injective.injOn)
    p.splitCoordinates.orthogonal
  have := FiniteDimensional.completeSpace ℝ ↥(p.forms.compactTangent p.space)
  exact compact_from_matrix (R := (NativeCoordinates.action u.sum).comp R.native.K.subtype)
    (u.C₃.cont.comp continuous_subtypeVal) hv hv'

include m in
theorem joint_action (hψ : Continuous ψ) (hc : Extension.Product {d | Direction d} C.u) :
    JointAction C S := by
  intro d hd x y
  let i := R.native.K.subtype
  let g (z : C.E × ℝ) := i (y * C.u z.1) * d z.2
  have hi : Continuous i := continuous_subtypeVal
  have hg : Continuous g :=
    (hi.comp (continuous_const.mul (C.chart.comp continuous_fst))).mul
      (hd.cont.comp continuous_snd)
  have hs : ContDiff ℝ ∞ (m.T ∘ g) := by
    simp only [Function.comp_def,g,map_mul]
    exact (contDiff_const.mul
      ((word_regular (R := m.T.comp i) (m.cont.comp hi) hc).comp contDiff_fst)).mul
      ((line_regular m.cont hd).comp contDiff_snd)
  have h := group_regular S C m hψ hg hs x
  have he : (fun z ↦ atGroup S (g z) x) =
      fun z : C.E × ℝ ↦ S.compact (L.τ (d z.2) x) (y*C.u z.1) := by
    funext z
    change atGroup S (R.native.K.subtype (y*C.u z.1) * d z.2) x = _
    rw [atGroup_apply,map_mul]
    exact S.translate _ _
  rw [he] at h
  exact h

include S m in
theorem induced_first (hψ : Continuous ψ) : InfinitesimalAction L.τ := by
  obtain ⟨C,hC⟩ := compact_exists (u := u)
  exact ((joint_action S C m hψ hC).compact S).first

end Directional

end BMSZ.Theory.GoodIntegral
