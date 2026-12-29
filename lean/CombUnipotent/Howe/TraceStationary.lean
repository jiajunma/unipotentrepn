import CombUnipotent.Howe.TraceSymbol
import CombUnipotent.Analysis.SphericalRootsCritical

/-!
# The square norm and commutator of a real Lie algebra element

At a minimum along the conjugacy class the commutator with the
Cartan involution vanishes. A normal nilpotent must be zero.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.Polar.Lie Analysis.RootDensity ClassicalSpace
open LinearMap Metric NormedSpace
open scoped Classical Matrix.Norms.Operator RealInnerProductSpace

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature}
  {G : Type} [Group G] [TopologicalSpace G] (M : C.MatrixModel G)

@[instance_reducible] def realCore (C : ClassicalSpace V) (R : Signature) :
    InnerProductSpace.Core ℝ (real C) where
  inner X Y := hs C R X.val Y.val
  conj_inner_symm X Y := hs_symm _ _
  re_inner_nonneg X := by
    by_cases e : X.val = 0
    · simp [e]
    exact (hs_pos R X.prop e).le
  add_left X Y Z := by simp
  smul_left X Y r := by simp
  definite X hx := by
    apply Subtype.ext
    exact by_contra fun h ↦ (hs_pos R X.prop h).ne' hx

def flipReal (X : real C) : real C := ⟨C.theta X.val,theta_real X.prop⟩

def bracketReal (H X : real C) : real C :=
  ⟨H.val * X.val - X.val * H.val,
    Analysis.Positive.ClassicalRoots.Native.commutator_real H.prop X.prop⟩

omit [FiniteDimensional ℂ V] in
theorem hs_bracket (X H : real C) :
    hs C R X.val (bracketReal H X).val =
      hs C R (flipReal H).val (bracketReal X (flipReal X)).val := by
  simp only [hs_apply,bracketReal,flipReal,C.theta_sq,map_sub]
  rw [trace_mul_comm,mul_assoc H.val,
    ← mul_assoc (C.theta X.val) X.val H.val,trace_mul_comm ℂ _ H.val]

theorem stationary_zero (R : Signature) (X : real C)
    (hn : IsNilpotent X.val) (h : ∀ H, hs C R X.val (bracketReal H X).val = 0) :
    X = 0 := by
  let B := bracketReal X (flipReal X)
  have hb := h (flipReal B)
  rw [hs_bracket,show flipReal (flipReal B) = B from Subtype.ext (C.theta_sq _)] at hb
  have hz : B.val = 0 := by_contra fun hne ↦ (hs_pos R B.prop hne).ne' hb
  have hc : Commute X.val (C.theta X.val) := sub_eq_zero.mp hz
  have ht := (isNilpotent_trace_of_isNilpotent (hc.symm.isNilpotent_mul_left hn)).eq_zero
  apply Subtype.ext
  by_contra he
  have hp := hs_pos R X.prop he
  rw [hs_apply,ht,Complex.zero_re,neg_zero,zero_div] at hp
  exact lt_irrefl _ hp

end BMSZ.Howe.Scale
