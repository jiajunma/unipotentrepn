import CombUnipotent.Analysis.NativeRallisBlockValues
import CombUnipotent.Analysis.NativeRallisBlockLocal

/-! # The joint action in local coordinates and its infinitesimal action -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology ContDiff
open scoped Classical ComplexConjugate

namespace Directional.OnBlocks

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.BlockRow Diagonal.Forms
open Analysis.RootDensity

attribute [local instance] ClassicalGroup.dk_compact

variable {A U R : ClassicalGroup} {s : Kind}
  {F : BlockRow A U R s}
  {u : F.Coordinates} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections R}

variable (S : ScalarSection u ψ L)
  (C : CompactCoordinates R.native.K)
  (m : Multiplication u.frame.native.large R.native.K.subtype)

theorem atGroup_product (p : u.frame.native.large) (j b : R.native.K) (w : L.X) :
    atGroup S (p.val * R.native.K.subtype j * R.native.K.subtype b) w =
      u.frame.native.char ψ p * S.compact (L.τ (R.native.K.subtype b) w) j := by
  rw [atGroup_apply,map_mul]
  exact S.formula _ p j

include C in
theorem group_regular (hψ : Continuous ψ)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X → R.G}
    (hx : Continuous x) (hs : ContDiff ℝ ∞ (m.T ∘ x)) (w : L.X) :
    ContDiff ℝ ∞ (fun z ↦ atGroup S (x z) w) := by
  exact smooth_from_compact C m hψ ((S.full _).mp (Set.mem_range_self w)).1
    (W := fun g ↦ atGroup S g w) (S.formula w) hx hs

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

end Directional.OnBlocks
end BMSZ.Theory.GoodIntegral
