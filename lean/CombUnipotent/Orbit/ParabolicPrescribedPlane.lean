import CombUnipotent.Orbit.ParabolicLeadingPlanes

/-! # A maximal real leading entry with prescribed residual plane -/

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

include Z hs hn hu

/-- Prescribe the entire kernel inside ker N. -/
theorem prescribed_leading (hL : Slice C N L)
    (hf : RegularPlane C (orthogonal s) (finrank ℂ (ker N) - finrank ℂ U) F)
    (hl : F ≤ ker N) (hd : Disjoint (radical C.B (ker N)) F) :
    ∃ S, Z.IsMaximal N s S ∧ range S ≤ L ∧ Z.leadingKernel N S = F := by
  have hd' : finrank ℂ (ker N) = finrank ℂ U + finrank ℂ F := by
    rw [hf.dim]
    omega
  obtain ⟨A,ha,_,he,hr,h⟩ := Z.choose_map hs hn hL hf.stable hl hd'.le
  have hm : MaxLeading (orthogonal s) C N A := by
    refine Or.inr ⟨h hd',Submodule.disjoint_def.mpr ?_,he.symm ▸ hf.regular⟩
    intro v hv hw
    exact Submodule.disjoint_def.mp hd v hw (he ▸ (show v ∈ ker N ⊓ ker A from ⟨hw.1,hv⟩))
  refine ⟨offDiagonal C D A,⟨Z.off_real ha,?_⟩,hr,?_⟩
  · rwa [← Z.adjoint_apply,Z.adjointEquiv.symm_apply_apply]
  · rwa [leadingKernel,← Z.adjoint_apply,Z.adjointEquiv.symm_apply_apply]

theorem prescribed_plane (hL : Slice C N L)
    (A : Gr R.space (orthogonal s) (finrank ℂ (ker N) - finrank ℂ U)) :
    ∃ S, Z.IsMaximal N s S ∧ range S ≤ L ∧ Z.leadingPlane N S = A.val := by
  obtain ⟨P,hp⟩ := Jordan.real_head hn 0
  let u := R.splitting (KernelComplement.of_head hp)
  obtain ⟨S,hS,hl,he⟩ := Z.prescribed_leading hs hn hu hL (u.lift_plane hs A.prop)
    (u.lift_le _) (u.lift_disjoint _)
  exact ⟨S,hS,hl,by rw [leadingPlane,he,u.image_lift]⟩

theorem planeMap_onto : Function.Surjective (Z.planeMap R hs hn hu) := by
  intro A
  obtain ⟨L,hL⟩ := hn.slice hs
  obtain ⟨S,hS,_,he⟩ := Z.prescribed_plane hs hn hu R hL A
  exact ⟨⟨S,hS⟩,Subtype.ext he⟩

end WittData
end BMSZ.Orbit.Parabolic
