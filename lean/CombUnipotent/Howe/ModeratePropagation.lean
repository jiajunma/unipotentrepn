import CombUnipotent.Howe.ModerateTesting

/-!
# Propagation through a central power

All compact words of a vector vanish along a net. If its central
image and the first derivatives of this image are bounded, then
every compact word of the central image also vanishes.
-/

noncomputable section
namespace BMSZ.Howe.Moderate
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open Sobolev Filter Topology
open scoped Classical InnerProductSpace ComplexConjugate

variable {E I B : Type} [AddCommGroup E] [Module ℂ E] [Fintype I] [Fintype B]
  {p : Seminorm ℂ E} {J : Form E} {K : I → Module.End ℂ E}
  {P : B → Module.End ℂ E} {T : Module.End ℂ E}
variable {Z : Type} {l : Filter Z} {x y : Z → E}

namespace Axes
variable (a : Axes p J K P T)
include a

theorem word_energy (h : Vanishes K p l x) (ht : Limited p l (fun z ↦ T (x z)))
    (w : List I) :
    Tendsto (fun z ↦ (J (run K w (x z)) (T (run K w (x z)))).re) l (𝓝 0) := by
  simp_rw [a.commute_run]
  exact a.move (fun v ↦ small_pair a.square (h v) ht) w w

theorem split_word (h : Vanishes K p l x) (ht : Limited p l (fun z ↦ T (x z)))
    (w : List I) (k : B) : SmallAt p l (fun z ↦ P k (run K w (x z))) :=
  a.small_split (h w) (fun i ↦ h (i :: w)) (a.word_energy h ht w) k

theorem central_tests (h : Vanishes K p l x) (ht : Limited p l (fun z ↦ T (x z)))
    (hy : First K P p l y) :
    Tests K J l (fun z ↦ T (x z)) y := by
  intro w
  simp_rw [← a.commute_run]
  exact a.test (x := fun z ↦ run K w (x z))
    (fun i ↦ h (i :: w)) (a.split_word h ht w) hy

theorem propagate (h : Vanishes K p l x) (ht : First K P p l (fun z ↦ T (x z))) :
    Vanishes K p l (fun z ↦ T (x z)) := by
  intro w
  apply SmallAt.of_sq
  simpa only [a.square,Complex.ofReal_re] using
    a.move (a.central_tests h ht.base ht) w w

end Axes
end BMSZ.Howe.Moderate
