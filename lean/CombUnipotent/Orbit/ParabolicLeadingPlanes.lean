import CombUnipotent.Orbit.ParabolicPlaneLift

/-! # The map S ↦ V_S of A.4(c) in the quotient of ker N -/

noncomputable section
namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}
  {H : ClassicalSpace (U × V × W)} {N : Module.End ℂ V} {A A' : V →ₗ[ℂ] U}
  {T T' : W →ₗ[ℂ] U} {s : Kind}

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

variable {S S' : W →ₗ[ℂ] V} {F L : Submodule ℂ V} {l : ℕ}
namespace WittData
variable (Z : WittData C D H) (hs : RowType C s 0) (hn : RealElement C N)
  (hu : finrank ℂ U < finrank ℂ (ker N)) (R : Reduction C N)

def leadingKernel (N : Module.End ℂ V) (S : W →ₗ[ℂ] V) : Submodule ℂ V :=
  ker N ⊓ ker (Z.adjointEquiv.symm S)

def leadingPlane (N : Module.End ℂ V) (S : W →ₗ[ℂ] V) :=
  kernelImage C N (Z.leadingKernel N S)

def maximalEntries (N : Module.End ℂ V) (s : Kind) := {S | Z.IsMaximal N s S}

include Z hs hn hu

theorem leading_regular (hS : Z.IsMaximal N s S) :
    RegularPlane C (orthogonal s) (finrank ℂ (ker N) - finrank ℂ U) (Z.leadingKernel N S) ∧
    Disjoint (radical C.B (ker N)) (Z.leadingKernel N S) := by
  obtain ⟨_,hd,hr⟩ := (maxLeading_small hu).mp hS.2
  exact ⟨⟨Stable.inter (kernel_stable hn) (Z.adjoint_real hs hS.1).ker,hS.2.dim,hr⟩,
    hd.symm.mono_right inf_le_right⟩

theorem leading_plane (hS : Z.IsMaximal N s S) :
    Z.leadingPlane N S ∈ Gr R.space (orthogonal s) (finrank ℂ (ker N) - finrank ℂ U) := by
  obtain ⟨hf,hd⟩ := Z.leading_regular hs hn hu hS
  obtain ⟨u,hi⟩ := R.section_containing hn hf.stable inf_le_left hd
  exact u.project_plane hs hi hf

theorem same_leading_small (hS : Z.IsMaximal N s S) (hS' : Z.IsMaximal N s S') :
    Z.SameLeading N S S' ↔ ∃ e, Preserves R.space R.space e ∧
      (Z.leadingPlane N S).map e.toLinearMap = Z.leadingPlane N S' := by
  obtain ⟨hf,hd⟩ := Z.leading_regular hs hn hu hS
  obtain ⟨hf',hd'⟩ := Z.leading_regular hs hn hu hS'
  exact (Z.leading_iff hs hn (Z.adjoint_real hs hS.1) (Z.adjoint_real hs hS'.1)).trans
    (R.conjugate_iff hn hf.stable inf_le_left hd hf'.stable inf_le_left hd')

def planeMap (hs : RowType C s 0) (hn : RealElement C N)
    (hu : finrank ℂ U < finrank ℂ (ker N)) (S : Z.maximalEntries N s) :
    Gr R.space (orthogonal s) (finrank ℂ (ker N) - finrank ℂ U) :=
  ⟨Z.leadingPlane N S.val,Z.leading_plane hs hn hu R S.prop⟩

end WittData
end BMSZ.Orbit.Parabolic
