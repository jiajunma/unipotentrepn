import CombUnipotent.Theory.GoodIntegralSchwartzControl

/-! # Uniform smoothness from simultaneous first-order identities -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open ContDiff Filter Topology BoundedContinuousFunction
open scoped Classical ComplexConjugate

namespace Schwartz

variable {I E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A first differential is bounded on a neighborhood of each point,
and is as regular as all the undifferentiated members of the family. -/
def Follows (U : I → E → Y) (M : E → Z) : Prop :=
  Controlled M ∧ ∀ n : ℕ, (∀ i, ContDiff ℝ n (U i)) → ContDiff ℝ n M

variable {U : I → E → Y}

theorem Follows.zero : Follows U (fun _ ↦ (0 : Z)) :=
  ⟨majorize continuous_const,fun _ _ ↦ contDiff_const⟩

theorem Follows.add {L M : E → Z} (hL : Follows U L) (hM : Follows U M) :
    Follows U (fun x ↦ L x + M x) :=
  ⟨hL.1.add hM.1,fun n h ↦ (hL.2 n h).add (hM.2 n h)⟩

theorem Follows.pair {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {b : E → F} (hb : ContDiff ℝ ∞ b) {i : I} (hu : Controlled (U i))
    (L : F →L[ℝ] Y →L[ℝ] Z) :
    Follows U (fun x ↦ L (b x) (U i x)) := by
  refine ⟨(majorize hb.continuous).bilin hu L,fun n h ↦ ?_⟩
  exact (L.contDiff.comp (hb.of_le (by simp))).clm_apply (h i)

def pairing (E A Y : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Module A Y] [IsBoundedSMul A Y] [IsScalarTower ℝ A Y] :
    (E →L[ℝ] A) →L[ℝ] Y →L[ℝ] E →L[ℝ] Y :=
  ((ContinuousLinearMap.compL ℝ E A Y).comp
    (ContinuousLinearMap.lsmul ℝ A (E := Y)).flip).flip

variable {G K : Type} [TopologicalSpace G] [TopologicalSpace K] [CompactSpace K]

theorem bootstrap (V : I → E → G →ᵇ C(K,ℂ))
    (h : ∀ i, ∃ L, Follows V L ∧ Tests (V i) L) :
    ∀ i, ContDiff ℝ ∞ (V i) := by
  have he (n : ℕ) : ∀ i, ContDiff ℝ n (V i) := by
    induction n with
    | zero =>
      intro i
      obtain ⟨L,hL,ht⟩ := h i
      rw [Nat.cast_zero,contDiff_zero]
      exact ht.continuous hL.1
    | succ n ih =>
      intro i
      obtain ⟨L,hL,ht⟩ := h i
      have h₁ := hL.2 n ih
      have hd := ht.lift h₁
      rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
      refine ⟨fun x ↦ (hd x).differentiableAt,by simp,?_⟩
      rw [show fderiv ℝ (V i) = L from funext fun x ↦ (hd x).fderiv]
      exact h₁
  exact fun i ↦ contDiff_infty.mpr (fun n ↦ he n i)

end Schwartz

end BMSZ.Theory.GoodIntegral.Directional
