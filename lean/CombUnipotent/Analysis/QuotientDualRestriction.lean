import CombUnipotent.Analysis.QuotientDualDouble
import CombUnipotent.Analysis.QuotientDualAmbient

/-! # Agreement with the second outside embedding in (7.7) -/

noncomputable section
namespace BMSZ.Analysis
open MeasureTheory

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {H G : Type*} [MeasurableSpace H] [MeasurableSpace G] {dh : Measure H} {dg : Measure G}
variable [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace U] [TopologicalSpace V]
variable {J Z : Type*} [AddCommGroup J] [Module ℂ J] [AddCommGroup Z] [Module ℂ Z]
  [TopologicalSpace J] [TopologicalSpace Z]
  {A : G → Pairing E U} {B : H × G → Pairing F V} {C : H → Pairing J Z}
  {a : G → ℝ} {b : H × G → ℝ} {d : H → ℝ}
  {P : Controlled A a} {Q : Controlled B b} {D : Controlled C d}
  {e : H} {i : G} {M : Move B e} {N : Move (B ∘ Prod.swap) i}



variable {K L : Type*} [Group K] [Group L] [MeasurableSpace L] [IsTopologicalAddGroup J]
  {O : L × H → Pairing (CompletedTensor F J) (CompletedTensor V Z)}
  {w : L × H → ℝ} {j : G → L} (ι : K →* L)

/-- The extra restriction identity for the second outside group. The
first restriction in DirectSumModel only addresses the other embedding. -/
def SecondRestriction (O : L × H → Pairing (CompletedTensor F J) (CompletedTensor V Z))
    (B : H × G → Pairing F V) (T : Positive.Target K C) (i : G) : Prop :=
  ∀ k h x y u v, O (ι k,h) (pureTensor x y) (pureTensor u v) =
    B (h,i) x u * C h (T.act k y) v

namespace Iterations
variable (I : Iterations dh dg P Q D M N) (T : Positive.Target K C)
  (S : Controlled O w) (ho : DirectSumModel O B C j)
  {R : Move O (j i)} (hR : R.Laws)

omit [IsTopologicalAddGroup J] in
theorem ambient (I : Iterations dh dg P Q D M N) (S : Controlled O w)
    (ho : DirectSumModel O B C j) {R : Move O (j i)} (hR : R.Laws) :
    QuotientDual.Ambient R (I.target.form i) dh :=
  ⟨hR,I.target.continuous i,I.direct_sum_pair S ho i⟩

variable (hr : SecondRestriction ι O B T i)

include S hr in
theorem second_coeff (k h) :
    O (ι k,h) = ((I.target.step i).integrand h).comp (T.onTensor F k).toLinearMap := by
  refine tensor_ext _ _ ?_ ?_ ?_
  · apply pairing_continuous _ S.hp S.hr (C := w (ι k,h))
    intro x y
    exact (S.bound (ι k,h) x y).trans_eq (by ring)
  · exact ((I.target.step i).cont h).comp
      (((T.onTensor F k).continuous.comp continuous_fst).prodMk continuous_snd)
  · intro x y u v
    rw [hr,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,T.onTensor_pure]
    exact ((I.target.step i).pure h x (T.act k y) u v).symm

include hr in
theorem reverse_eq (k : K) :
    (I.ambient S ho hR).left (ι k) = (I.reverseTarget T).act k := by
  ext x
  obtain ⟨x,rfl⟩ := (I.target.form i).ker.mkQ_surjective x
  apply sub_eq_zero.mp
  apply Pairing.reduce_left
  intro y
  obtain ⟨y,rfl⟩ := (I.target.form i).flip.ker.mkQ_surjective y
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero,(I.ambient S ho hR).coefficient]
  simp_rw [I.second_coeff ι T S hr]
  rfl

include hr in
theorem reverse_dual_eq (k : K) :
    (I.ambient S ho hR).right (ι k) = (I.reverseTarget T).dual k := by
  ext y
  apply (I.ambient S ho hR).paired.ext
  intro x
  rw [(I.ambient S ho hR).paired.adjoint,← map_inv,I.reverse_eq ι T S ho hR hr]
  exact (T.reduced_adjoint (I.target.step i) k x y).symm

variable [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
  [PolynormableSpace ℂ E] [PolynormableSpace ℂ F] [PolynormableSpace ℂ J]
  [FirstCountableTopology E] [FirstCountableTopology F] [FirstCountableTopology J]

include hr in
theorem intertwines_ambient {φ : I.LeftLift ≃L[ℂ] I.RightLift}
    (hφ : ∀ x, φ (I.left.form.ker.mkQ (I.fromLeft x)) = I.right.form.ker.mkQ (I.fromRight x))
    (k : K) (x) : φ (T.onQuotient I.left k (φ.symm (I.right.form.ker.mkQ x))) =
      I.right.form.ker.mkQ (CompletedTensor.map (ContinuousLinearMap.id ℂ E)
        ((I.ambient S ho hR).left (ι k)) x) := by
  rw [I.intertwines_target T hφ,φ.apply_symm_apply,I.reverse_eq ι T S ho hR hr]
  rfl

end Iterations
end BMSZ.Analysis
