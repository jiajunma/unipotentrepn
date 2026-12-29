import CombUnipotent.Howe.PrescribedDensity
import CombUnipotent.Analysis.NativeRallisSourceAdjoint

/-!
# Transferring compact derivatives across the smooth pairing

Move a power of the elliptic operator across the given pairing.
The range of that power is dense for the original Fréchet topology,
which removes the preliminary restriction on the source vector.
-/

noncomputable section
namespace BMSZ.Howe.Prescribed
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open Analysis.SectionTen.HarishChandra
open Theta Filter Topology RallisRange.SourceNorms
open scoped Classical InnerProductSpace ComplexConjugate

variable {S : ClassicalGroup} (d : S.CoverData) (A : CartanAxes S.space S.sig)
  {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  {π : S.G →* (E →L[ℂ] E)} (w : WeakAction (S := S) π)
variable {V : Type} [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  {σ : S.G →* (V →L[ℂ] V)} (z : WeakAction (S := S) σ)
  {B : Pairing E V}

theorem elliptic_adjoint (b : Paired (⇑π) (⇑σ) B) (x : E) (y : V) :
    B x (elliptic d A z y) = B (elliptic d A w x) y := by
  have h (i : CompactIndex S.space) (u : E) (v : V) :
      B u (Sobolev.generator d A z i v) = - B (Sobolev.generator d A w i u) v :=
    infinitesimal_adjoint d w z b (A.a i) u v
  rw [elliptic_apply,elliptic_apply]
  simp only [map_sub,map_sum,LinearMap.sub_apply,LinearMap.sum_apply,h,neg_neg]

theorem power_adjoint (b : Paired (⇑π) (⇑σ) B) (n : ℕ) (x : E) (y : V) :
    B x ((elliptic d A z ^ n) y) = B ((elliptic d A w ^ n) x) y := by
  induction n generalizing x with
  | zero => simp only [pow_zero,one_apply_eq_self]
  | succ n ih =>
    rw [pow_succ',pow_succ (elliptic d A w),mul_apply_eq_comp,mul_apply_eq_comp,
      elliptic_adjoint d A w z b,ih]

variable {p : Seminorm ℂ E} (hp : Continuous p) (hf : HasForm p)
  (hi : ∀ x, p x = 0 → x = 0) (hc : ExactCost π p) (b : Contragredient d π σ B)

include b hp hf hi hc in
theorem estimate :
    ∃ q : Seminorm ℂ V, Continuous q ∧ ∀ x y, ‖B x y‖ ≤ p x * q y := by
  have := b.left.poly
  have := b.right.poly
  obtain ⟨A⟩ := CartanAxes.exists_axes S.space S.sig
  let w := b.left.toSmoothModerate.weakAction
  let z := b.right.toSmoothModerate.weakAction
  obtain ⟨r,s,hr,hs,hb⟩ := OpenCell.Frechet.pairing_seminorms b.pairing.continuous
  obtain ⟨n,C,hC,h⟩ := power_bound d A w hp hf hi hc.isometry b.left hc r hr
  let D : NNReal := ⟨C,hC⟩
  let q := D • s.comp (elliptic d A z ^ n)
  refine ⟨q,continuous_const.mul (hs.comp (power_continuous d A z n)),fun x y ↦ ?_⟩
  have hl : Continuous fun t ↦ ‖B t y‖ :=
    (b.pairing.continuous.comp (continuous_id.prodMk (continuous_const (y := y)))).norm
  refine (power_dense d A w hp hf hi hc.isometry b.left n).induction_on
    (p := fun t ↦ ‖B t y‖ ≤ p t * q y) x (isClosed_le hl (hp.mul continuous_const)) ?_
  intro t
  rw [← power_adjoint d A w z b.pairing]
  apply (hb _ _).trans
  apply (mul_le_mul_of_nonneg_right (h _) (apply_nonneg s _)).trans_eq
  change C * p ((elliptic d A w ^ n) t) * s ((elliptic d A z ^ n) y) =
    p ((elliptic d A w ^ n) t) * (C * s ((elliptic d A z ^ n) y))
  ring

end BMSZ.Howe.Prescribed
