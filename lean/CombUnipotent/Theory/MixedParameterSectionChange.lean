import CombUnipotent.Theory.MixedParameterLinearComparison

/-! # Change of inducing action at a fixed Levi map -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

open InducedUnitary MeasureTheory
open Analysis.OpenCell.Compact (Direction)

namespace AtLevi
variable {G H : Type} [_root_.Group G] [_root_.Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {A : Decomposition Q dk} {l : Q →* H} {X X' : Action H} {Y : Action G}
  (m : AtLevi A l X Y) (e : Action.Match X X')

def change : AtLevi A l X' Y where
  realize := (ContinuousLinearMap.compLeftContinuous ℂ G e.f).comp m.realize
  faithful := by
    intro x y he
    apply m.faithful
    exact ContinuousMap.ext (fun g ↦ e.top.injective (ContinuousMap.congr_fun he g))
  covariance q a x := by
    change e.f (m.realize x (q.val*a)) = _ • X'.act _ (e.f (m.realize x a))
    rw [m.covariance,map_smul,e.intertwines]
  translate g a x := congrArg e.f (m.translate g a x)

theorem change_value (x : Y.V) (g : G) : (m.change e).realize x g = e.f (m.realize x g) := rfl

theorem change_full (h : m.Full) : (m.change e).Full := by
  refine ⟨h.complete,fun y ↦ (h.smooth y).comp e.f,?_⟩
  intro f hf hq
  let u := GoodTower.equivalence e
  let v := u.symm.toContinuousLinearMap
  have hc : SmoothInduction.Covariant m.sections (v ∘ f) := by
    intro q g
    apply u.injective
    change u (u.symm (f (q.val*g))) =
      u ((Real.sqrt (A.δ q) : ℂ) • X.act (l q) (u.symm (f g)))
    rw [u.apply_symm_apply,map_smul]
    have he : ∀ t x, u (X.act t x) = X'.act t (u x) := GoodTower.intertwines e
    rw [he,u.apply_symm_apply]
    exact hq q g
  obtain ⟨y,hy⟩ := h.onto _ (hf.comp v) hc
  refine ⟨y,fun g ↦ ?_⟩
  change u (m.sections.realize y g) = f g
  rw [hy]
  exact u.apply_symm_apply _

end AtLevi

end BMSZ.Theory.MixedParameter
