import CombUnipotent.LeviExtension.LatticeGeneration
import CombUnipotent.LeviExtension.ColumnLocal

/-! # The parameter lattice over the localized polynomial ring -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Module

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}

open Columns
namespace ParameterLattice

variable (L : ParameterLattice M) [Module Scalars X]
  (hc : ∀ (r : Scalars) x, x ∈ L.A → r • x ∈ L.A)
  (hz : ∀ x, L.z x = parameter • x)

include hc hz in
/-- The actual axis at the specified inducing parameter. -/
theorem localAxis [IsScalarTower ℂ Scalars X] : L.Axis Scalars where
  closed := hc
  parameter r x := by
    rw [hz,hz,smul_comm]
  residue r := by
    obtain ⟨c,t,e⟩ := residue_at_origin r
    refine ⟨c,t,fun x ↦ ?_⟩
    rw [e,add_smul,IsScalarTower.algebraMap_smul,hz,mul_smul]

include hz in
theorem parameter_power (n : ℕ) (x : X) : (L.z ^ n) x = parameter ^ n • x := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_smul]; rfl
  | succ n ih =>
    rw [pow_succ',Module.End.mul_eq_comp,LinearMap.comp_apply,hz,ih,pow_succ',mul_smul]

include hc hz in
theorem clear_span {ι : Type} {v : ι → X} {x : X} (hx : x ∈ Submodule.span Scalars (Set.range v))
    {n : ℕ} (h : ∀ i, parameter ^ n • v i ∈ L.A) : (L.z ^ n) x ∈ L.A := by
  rw [L.parameter_power hz]
  induction hx using Submodule.span_induction with
  | mem _ h' =>
    obtain ⟨i,rfl⟩ := h'
    exact h i
  | zero => rw [smul_zero]; exact L.A.zero_mem
  | add x y _ _ h₁ h₂ => rw [smul_add]; exact L.A.add_mem h₁ h₂
  | smul r x _ h₁ => rw [smul_comm]; exact hc _ _ h₁

end ParameterLattice
end BMSZ.Theory.LeviExtension
