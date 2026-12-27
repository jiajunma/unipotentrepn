import CombUnipotent.Cartans.RealMatrixSymmetry
import CombUnipotent.Cartans.RealMatrixSemisimple
import CombUnipotent.Cartans.RealMatrixChoose

/-! # Common eigenspaces of a theta-stable real abelian family -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V]

variable {U : Type} [AddCommGroup U] [Module ℝ U] {C : ClassicalSpace V}

/-- The real linear structure is specified by its two operations.
This avoids imposing a second scalar action on the classical space. -/
structure Toral (C : ClassicalSpace V) (U : Type) [AddCommGroup U] [Module ℝ U] where
  op : U → End ℂ V
  add (u v) : op (u+v) = op u + op v
  smul (a : ℝ) (u) : op (a • u) = (a:ℂ) • op u
  skew : ∀ u, op u ∈ C.g
  real : ∀ u, C.IsReal (op u)
  abelian : ∀ u v, Commute (op u) (op v)
  stable : ∀ u, ∃ v, C.theta (op u) = op v

namespace Toral
variable (F : Toral C U)

abbrev complexification := Submodule.span ℂ (Set.range F.op)

def lift (u : U) : F.complexification :=
  ⟨F.op u,Submodule.subset_span ⟨u,rfl⟩⟩

theorem normal (u : U) : Commute (F.op u) (C.theta (F.op u)) := by
  obtain ⟨v,hv⟩ := F.stable u
  rw [hv]
  exact F.abelian _ _

def joint (μ : U → ℂ) := ⨅ u : U, (F.op u).eigenspace (μ u)

theorem common [FiniteDimensional ℂ V] : ⨆ μ, F.joint μ = ⊤ := by
  apply top_unique
  have he := iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    F.op (fun i j _ ↦ F.abelian i j) (fun _ ↦ iSup_maxGenEigenspace_eq_top _)
  rw [← he]
  exact iSup_mono fun μ ↦ iInf_mono fun u ↦
    ordinary (F.skew u) (F.real u) (F.normal u) (μ u)

theorem joint_iff (μ : U → ℂ) (x : V) :
    x ∈ F.joint μ ↔ ∀ u, F.op u x = μ u • x := by
  simp [joint,Submodule.mem_iInf]

theorem opposite (u : U) (μ : ℂ) (x : V) (h : F.op u x = μ • x) :
    F.op u (K C x) = -μ • K C x := by
  have he := C.theta_L (C.theta (F.op u)) x
  rw [C.theta_sq,theta_eigen (F.skew u) (F.real u) (F.normal u) h,map_smul] at he
  rw [K,← F.real u,he,map_smulₛₗ C.J,map_neg,starRingEnd_apply,starRingEnd_apply,star_star]

end Toral

end BMSZ.Counting.RealMatrix.Regular
