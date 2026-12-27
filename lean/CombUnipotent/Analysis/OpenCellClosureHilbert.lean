import CombUnipotent.Analysis.OpenCellClosureWords

/-! # The compact Hilbert norms of a dual pair -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Closure
open scoped InnerProductSpace
variable {H D A U : Type*} [Group H]
  [AddCommGroup D] [Module ℂ D] [UniformSpace D] [IsUniformAddGroup D]
  [AddCommGroup A] [Module ℂ A] [UniformSpace A] [IsUniformAddGroup A]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [IsUniformAddGroup U]
  {π : H → D →L[ℂ] D} {σ : H → A →L[ℂ] A} {ρ : H → U →L[ℂ] U}
  {B : Pairing D A} {C : Pairing D U} {φ : A →L[ℂ] U}
variable {K Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {i : K → H} {j : A →L[ℂ] Q} {v : D →L⋆[ℂ] Q}

/-- A common dense Hilbert pairing on the two small models. Only compact
adjointness is needed for this metric, and no identification of the two
smooth subspaces is assumed. -/
structure MetricPair (i : K → H) (σ : H → A →L[ℂ] A) (B : Pairing D A)
    (j : A →L[ℂ] Q) (v : D →L⋆[ℂ] Q) : Prop where
  dense : DenseRange j
  value : ∀ d a, B d a = ⟪v d,j a⟫_ℂ
  compact : ∀ k x y, ⟪j (σ (i k) x),j y⟫_ℂ = ⟪j x,j (σ (i k)⁻¹ y)⟫_ℂ

def normA (j : A →L[ℂ] Q) : Seminorm ℂ A := (normSeminorm ℂ Q).comp j.toLinearMap

def normD (v : D →L⋆[ℂ] Q) : Seminorm ℂ D where
  toFun d := ‖v d‖
  map_zero' := by simp
  add_le' x y := by rw [map_add]; exact norm_add_le _ _
  neg' x := by simp
  smul' c x := by simp [map_smulₛₗ,norm_smul]

namespace MetricPair
variable (m : MetricPair i σ B j v)

include m in
omit [IsUniformAddGroup A] [IsUniformAddGroup D] in
theorem match_iff (d : D) (a : A) :
    v d = j a ↔ ∀ x, B d x = ⟪j a,j x⟫_ℂ := by
  constructor
  · exact fun e x ↦ by rw [m.value,e]
  intro h
  apply ext_inner_right ℂ
  intro y
  refine m.dense.induction_on y (p := fun z ↦ ⟪v d,z⟫_ℂ = ⟪j a,z⟫_ℂ) (isClosed_eq
    (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
  intro x
  rw [← m.value,h]

include m in
omit [IsUniformAddGroup A] [IsUniformAddGroup D] in
theorem translate (b : QuotientDual.Paired π σ B) {d a} (h : v d = j a) (k) :
    v (π (i k) d) = j (σ (i k) a) := by
  apply (m.match_iff _ _).mpr
  intro x
  rw [m.compact,← (m.match_iff _ _).mp h,b.adjoint,inv_inv]

end MetricPair
end Closure
end BMSZ.Analysis.OpenCell
