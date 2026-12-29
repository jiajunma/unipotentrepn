import CombUnipotent.Orbit.ParabolicLarge

/-! # Surjectivity onto the slice and (A.9) for each actual kernel form -/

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

variable {S : W →ₗ[ℂ] V} {L : Submodule ℂ V}
namespace WittData
variable (Z : WittData C D H) (hs : RowType C s 0) (hn : RealElement C N)
  (hu : finrank ℂ (ker N) ≤ finrank ℂ U)

include Z hn hu in
theorem maximal_iff_onto (hL : Slice C N L) (hl : range S ≤ L)
    (hS : Intertwines Z.right C.J S) :
    Z.IsMaximal N s S ↔ range S = L := by
  let P := assemble C D N (Z.adjointEquiv.symm S) 0
  have hc : P.Compatible C D := Z.compatible hn.skew (by simp)
  have he : range P.middle = range N ⊔ range S := by
    rw [range_middle]
    exact congrArg (range N ⊔ ·) (congrArg range (Z.adjoint_inverse S))
  rw [IsMaximal,and_iff_right hS,maxLeading_large hu]
  change P.residual = ⊥ ↔ _
  constructor
  · intro h
    have ht : range N ⊔ range S = ⊤ := by
      rw [← he,hc.range_middle,h]
      exact top_unique fun y _ x hx ↦ by rw [show x = 0 from hx,map_zero,LinearMap.zero_apply]
    apply le_antisymm hl
    intro y hy
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (show y ∈ range N ⊔ range S by rw [ht]; trivial)
    have hz := Submodule.disjoint_def.mp hL.compl.disjoint u hu
      (by simpa using L.sub_mem hy (hl hv))
    rwa [hz,zero_add]
  · intro h
    rw [← hc.orthogonal_middle,he,h,hL.compl.sup_eq_top]
    exact eq_bot_iff.mpr fun x hx ↦ C.nondegenerate.2 x fun y ↦ hx _ trivial

include Z hs hn hu
theorem large_index (hd : Disjoint (range N) (range S)) (hm : Z.IsMaximal N s S)
    (B : KernelForm C.ε (orthogonal s) hm.1.ker.op)
    (hx : RealElement H (Z.sectionAt N T S))
    (ht : BilinForm.restrict (D.comp T) (ker S) = B.form) :
    orbitIndex H (Z.sectionAt N T S) (axis U V W) =
      if C.ε = 1 ∧ Odd (finrank ℂ (ker S)) then 2 else 1 := by
  have hr := (Z.kernel_sharp hs hn hd hm hx).mpr (by rw [ht]; exact B.regular)
  have hd' : Disjoint (range N) (range (offDiagonal C D (Z.adjointEquiv.symm S))) := by
    rwa [Z.adjoint_inverse]
  obtain ⟨R,hh,he,_⟩ := Z.to_corner hs hn hx hd'
  obtain ⟨ha,hR,hc⟩ := Z.raw (hh.real hx)
  have hw := Z.realize hn ha hR ((Z.compatible (A := Z.adjointEquiv.symm S) hn.skew hc).representative
    hs.sign hd' he (hr.mono fun i ↦ (hh.ranks i).le))
  have hk : finrank ℂ (ker S) = finrank ℂ U - finrank ℂ (ker N) := by
    rw [← Z.adjoint_inverse S]
    exact hw.dim_ker_S
  refine hh.index.symm.trans ((hw.toRealBlock.prop_A_6_b hu).trans ?_)
  change (if orthogonal s then 1 + (finrank ℂ U - finrank ℂ (ker N)) % 2 else 1) = _
  rw [hs.sign,← hk]
  cases orthogonal s
  · norm_num
  · simp [Nat.odd_iff]
    split_ifs <;> omega

end WittData
end BMSZ.Orbit.Parabolic
