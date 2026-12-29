import CombUnipotent.Orbit.ParabolicInducedFibre

/-! # The correspondence on actual forms and real matrices in JAMS A.6(a) -/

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
variable {S : W →ₗ[ℂ] V} {L : Submodule ℂ W} {X Y : Module.End ℂ (U × V × W)}
namespace WittData
variable (Z : WittData C D H) (hs : RowType C s 0) (hn : RealElement C N)
  {hS : Intertwines Z.right C.J S}
  {B B' : KernelForm C.ε (orthogonal s) hS.ker.op}

/-- Permit any real extension of the prescribed form. -/
def KernelGraph (N : Module.End ℂ V) (s : Kind) {S : W →ₗ[ℂ] V}
    (hS : Intertwines Z.right C.J S) (B : KernelForm C.ε (orthogonal s) hS.ker.op)
    (X : Module.End ℂ (U × V × W)) :=
  ∃ T, RealElement H (Z.sectionAt N T S) ∧
    BilinForm.restrict (D.comp T) (ker S) = B.form ∧ RealOrbit H (Z.sectionAt N T S) X

include Z hs hn

theorem kernel_sharp (hd : Disjoint (range N) (range S))
    (hm : Z.IsMaximal N s S) (hx : RealElement H (Z.sectionAt N T S)) :
    Sharp (orthogonal s) (finrank ℂ U) N (Z.sectionAt N T S) ↔
      RegularOn (!orthogonal s) (BilinForm.restrict (D.comp T) (ker S)) := by
  have h : Disjoint (range N) (range (offDiagonal C D (Z.adjointEquiv.symm S))) := by
    rwa [Z.adjoint_inverse]
  rw [sectionAt,Z.transverse_iff hs hn h hx,Z.adjoint_inverse,and_iff_right hm.2,regular_restrict]

theorem kernel_restriction (hd : Disjoint (range N) (range S))
    (hm : Z.IsMaximal N s S) (hx : RealElement H (Z.sectionAt N T S))
    (hr : Sharp (orthogonal s) (finrank ℂ U) N (Z.sectionAt N T S)) :
    ∃ B, Z.KernelGraph N s hm.1 B (Z.sectionAt N T S) := by
  obtain ⟨_,ht,hc⟩ := Z.raw hx
  have hf := (Z.kernel_sharp hs hn hd hm hx).mp hr
  refine ⟨⟨_,fun x y ↦ hc x y,?_,hf⟩,T,hx,rfl,RealOrbit.refl _ _⟩
  intro w z
  change D (T (Z.right w)) (Z.right z) = conj (D (T w) z)
  rw [← ht,Z.pairing]

theorem kernel_graph_iff (hd : Disjoint (range N) (range S)) (hm : Z.IsMaximal N s S)
    (hx : Z.KernelGraph N s hS B X) (hy : Z.KernelGraph N s hS B' Y) :
    (KernelForm.congruence _ _ _).r B B' ↔ RealOrbit H X Y := by
  obtain ⟨T,ht,hB,he⟩ := hx
  obtain ⟨T',ht',hB',he'⟩ := hy
  have hr := (Z.kernel_sharp hs hn hd hm ht).mpr (by rw [hB]; exact B.regular)
  have h : Disjoint (range N) (range (offDiagonal C D (Z.adjointEquiv.symm S))) := by
    rwa [Z.adjoint_inverse]
  have hk := Z.sharp_corner_iff hs hn h ht ht' hr
  have eq : RealOrbit H X Y ↔ RealOrbit H (Z.sectionAt N T S) (Z.sectionAt N T' S) :=
    ⟨fun g ↦ (he.trans g).trans he'.symm,fun g ↦ (he.symm.trans g).trans he'⟩
  rw [eq,sectionAt,sectionAt,hk]
  have hk' : CornerOrbit D (Z.off_real (Z.raw ht).1).ker T T' ↔ CornerOrbit D hS.ker T T' := by
    have hK : ∀ {K : Submodule ℂ W} (hs' : Hermitian.Stable Z.right K),
        K = ker S → (CornerOrbit D hs' T T' ↔ CornerOrbit D hS.ker T T') := by
      intro K hK heq
      subst K
      rfl
    exact hK _ (congrArg ker (Z.adjoint_inverse S))
  rw [hk']
  change (∃ k : ker S ≃ₗ[ℂ] ker S, Intertwines hS.ker.op hS.ker.op k.toLinearMap ∧
    ∀ x y, B'.form (k x) (k y) = B.form x y) ↔ _
  rw [← hB,← hB']
  rfl

end WittData
end BMSZ.Orbit.Parabolic
