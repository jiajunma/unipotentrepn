import CombUnipotent.Howe.ModerateTopology
import CombUnipotent.Analysis.NativeRallisSourceDualForm

/-!
# Both topologies on a realization of a contragredient pair

It suffices to control the original norm. Translation on the
dual uses the inverse group element, with the local estimate
on negative time. No Casimir estimate on the original side
or the dual is required.
-/

noncomputable section
namespace BMSZ.Howe.Moderate
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open Sobolev Filter Topology
open scoped Classical InnerProductSpace ComplexConjugate
open Analysis.OpenCell.Closure RallisRange.SourceNorms

variable {A : ClassicalGroup} {d : A.CoverData}
  {E V Q : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (V →L[ℂ] V)} {B : Pairing E V}
  {j : E →L[ℂ] Q} {v : V →L⋆[ℂ] Q}
  (b : Contragredient d π σ B) (h : ∀ x y, B x y = ⟪v y,j x⟫_ℂ)
  (hd : DenseRange j) (hc : ExactCost π (normA j))

include b h

theorem left_injective : Function.Injective j := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply b.pairing.left x
  intro y
  rw [h,hx,inner_zero_right]

theorem right_injective : Function.Injective v := by
  intro y z e
  apply b.pairing.ext
  intro x
  rw [h,h,e]

include hc in
theorem left_topology :
    SmoothTopology (⇑π ∘ A.native.K.subtype) {t | Direction t} (normA j) :=
  exact_topology d b.left j.continuous.norm (normA_form j)
    (fun x hx ↦ left_injective b h
      ((norm_eq_zero.mp (show ‖j x‖ = 0 from hx)).trans (map_zero _).symm)) hc

include hd hc

theorem dual_isometry (k : A.native.K) (y : V) :
    normD v (σ k.val y) = normD v y := by
  have hl (a : A.native.K) (z : V) : normD v (σ a.val z) ≤ normD v z := by
    have he : ∀ x, normA j (π a.val⁻¹ x) ≤ 1 * normA j x := by
      intro x
      rw [one_mul]
      exact (hc.isometry a⁻¹ x).le
    exact (transfer_shift h hd b.pairing (g := a.val) one_pos.le he z).trans_eq (one_mul _)
  refine le_antisymm (hl k y) ?_
  have hh := hl k⁻¹ (σ k.val y)
  rw [Subgroup.coe_inv,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self] at hh
  exact hh

theorem right_topology :
    SmoothTopology (⇑σ ∘ A.native.K.subtype) {t | Direction t} (normD v) := by
  obtain ⟨q,eq⟩ := dual_controlled h hd b.pairing hc
  have ha := dual_growth h hd b.pairing (local_of_exact d hc)
  rw [← eq]
  refine controlled_topology d b.right q ?_ ?_ ?_ ?_
  · rw [eq];exact normD_form v
  · rw [eq]
    exact fun y hy ↦ right_injective b h
      ((norm_eq_zero.mp (show ‖v y‖ = 0 from hy)).trans (map_zero _).symm)
  · rw [eq];exact ha
  rw [eq]
  exact dual_isometry b h hd hc

end BMSZ.Howe.Moderate
