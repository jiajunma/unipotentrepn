import CombUnipotent.Howe.CentralSplit

/-! # Projection along the linear span of brackets -/

noncomputable section
namespace BMSZ.Theory.CentralTrace
open Paper.JAMS Paper.JAMS.AdjointSpace UniversalEnvelopingAlgebra
open scoped Classical InnerProductSpace
attribute [local instance 100] LieRing.ofAssociativeRing
variable {L U : Type} [Ring U] [Algebra ℂ U] {g : L → U} {d : L → L}

variable (hg : Algebra.adjoin ℂ (Set.range g) = ⊤) (hr : ∀ u, Realized g d u)

def project : U →ₗ[ℂ] Subalgebra.center ℂ U where
  toFun u := (split_exists hg hr u).choose
  map_add' u v := by
    apply split_unique hr (split_exists hg hr (u+v)).choose_spec
    change u + v - (_ + _) ∈ brackets g
    rw [add_sub_add_comm]
    exact (brackets g).add_mem (split_exists hg hr u).choose_spec (split_exists hg hr v).choose_spec
  map_smul' c u := by
    apply split_unique hr (split_exists hg hr (c • u)).choose_spec
    change c • u - c • _ ∈ brackets g
    rw [← smul_sub]
    exact (brackets g).smul_mem _ (split_exists hg hr u).choose_spec

theorem residual (u : U) : u - (project hg hr u).val ∈ brackets g :=
  (split_exists hg hr u).choose_spec

theorem project_eq {u : U} {z : Subalgebra.center ℂ U} :
    project hg hr u = z ↔ u - z.val ∈ brackets g :=
  ⟨fun e ↦ e ▸ residual hg hr u, split_unique hr (residual hg hr u)⟩

theorem project_center (z : Subalgebra.center ℂ U) : project hg hr z.val = z := by
  rw [project_eq,sub_self]
  exact Submodule.zero_mem _

theorem project_brackets {u : U} (h : u ∈ brackets g) : project hg hr u = 0 := by
  rw [project_eq,Subalgebra.coe_zero,sub_zero]
  exact h

theorem project_one : project hg hr 1 = 1 := project_center hg hr 1

theorem project_mul (z : Subalgebra.center ℂ U) (u : U) :
    project hg hr (z.val * u) = z * project hg hr u := by
  rw [project_eq,Subalgebra.coe_mul,← mul_sub]
  have h : brackets g ≤ (brackets g).comap (LinearMap.mul ℂ U z.val) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,y,rfl⟩
    change z.val * (g x*y-y*g x) ∈ brackets g
    rw [central_left_commutator]
    exact bracket_mem _ _
  exact h (residual hg hr _)

theorem project_cyclic (u v : U) : project hg hr (u*v) = project hg hr (v*u) := by
  have hu : u ∈ Algebra.adjoin ℂ (Set.range g) := by rw [hg]; trivial
  induction hu using Algebra.adjoin_induction generalizing v with
  | mem _ hx =>
    obtain ⟨x,rfl⟩ := hx
    exact sub_eq_zero.mp ((map_sub _ _ _).symm.trans (project_brackets hg hr (bracket_mem x v)))
  | algebraMap c => rw [Algebra.commutes]
  | add _ _ _ _ ha hb => rw [add_mul,mul_add,map_add,map_add,ha,hb]
  | mul a b _ _ ha hb => rw [mul_assoc,ha,mul_assoc b,hb,mul_assoc v]

end BMSZ.Theory.CentralTrace
