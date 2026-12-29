import CombUnipotent.Howe.ModerateDefect

/-!
# Controlling the noncompact derivatives

A difference of sums of squares is tested only against the vector
it acts on. This permits a central operator which is unbounded
in the chosen norm.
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

structure Axes (p : Seminorm ℂ E) (J : Form E) (K : I → Module.End ℂ E)
    (P : B → Module.End ℂ E) (T : Module.End ℂ E) : Prop where
  square : ∀ x, J x x = ↑((p x)^2)
  skew : ∀ i, Skew J (K i)
  bounded : ∀ k, ∃ C : ℝ, 0 ≤ C ∧ Defect p J (P k) C
  energy : ∀ x, T x = (∑ i, K i (K i x)) - (∑ k, P k (P k x))
  commute : ∀ i, Commute T (K i)

namespace Axes
variable (a : Axes p J K P T)
include a

theorem energy_estimate : ∃ M : ℝ, ∀ x,
    (∑ k, p (P k x)^2) ≤ M * p x^2 + 2 * (∑ i, p (K i x)^2) + 2 * (J x (T x)).re := by
  choose C hc h using a.bounded
  refine ⟨∑ k, C k ^ 2,fun x ↦ ?_⟩
  have he := Finset.sum_le_sum (s := Finset.univ) (fun k _ ↦ (h k).energy a.square x)
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum] at he
  rw [a.energy,map_sub,map_sum,map_sum,Complex.sub_re,Complex.re_sum,Complex.re_sum]
  simp_rw [fun i ↦ (a.skew i).energy a.square x,Finset.sum_neg_distrib]
  linarith

variable {Z : Type} {l : Filter Z} {x y : Z → E}

theorem small_split (hx : SmallAt p l x) (hk : ∀ i, SmallAt p l (fun z ↦ K i (x z)))
    (ht : Tendsto (fun z ↦ (J (x z) (T (x z))).re) l (𝓝 0)) (k : B) :
    SmallAt p l (fun z ↦ P k (x z)) := by
  obtain ⟨M,hM⟩ := a.energy_estimate
  have hs : Tendsto (fun z ↦ ∑ i, p (K i (x z))^2) l (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ
      (fun i _ ↦ (show Tendsto _ _ _ from hk i).pow 2)
  have hh := (((show Tendsto _ _ _ from hx).pow 2).const_mul M).add
    (hs.const_mul 2) |>.add (ht.const_mul 2)
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hh
  refine SmallAt.of_sq (squeeze_zero (fun _ ↦ sq_nonneg _) (fun z ↦ ?_) hh)
  exact (Finset.single_le_sum (f := fun i ↦ p (P i (x z))^2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans (hM _)

end Axes
end BMSZ.Howe.Moderate
