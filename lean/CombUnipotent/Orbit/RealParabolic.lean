import CombUnipotent.Orbit.ParabolicRecognition
import CombUnipotent.Orbit.OpenOrbit

/-! # The real affine fibres in Appendix A -/

noncomputable section

namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ W] {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}
  {H : ClassicalSpace (U × V × W)} {N : Module.End ℂ V} {A : V →ₗ[ℂ] U}
  {T : W →ₗ[ℂ] U} {s : Kind} {L : Submodule ℂ V}
  {X Y R : Module.End ℂ (U × V × W)} {M : Set (Module.End ℂ V)}
  {N' : Module.End ℂ V} {l : ℕ} {xs : DualPart}
open SYD

/-- All real blocks with the actual middle matrix fixed. -/
def fibre (C : ClassicalSpace V) (D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    (H : ClassicalSpace (U × V × W)) (N : Module.End ℂ V) :=
  {X | RealElement H X ∧ ∃ A T, X = (assemble C D N A T).block}

/-- The union over any subset of the Levi orbit. -/
def family (C : ClassicalSpace V) (D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    (H : ClassicalSpace (U × V × W)) (M : Set (Module.End ℂ V)) :=
  {X | ∃ N ∈ M, X ∈ fibre C D H N}

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] in
theorem fibre_line (hx : X ∈ fibre C D H N) (hy : Y ∈ fibre C D H N) (t : ℝ) :
    X + (t : ℂ) • (Y-X) ∈ fibre C D H N := by
  obtain ⟨hx,A,T,rfl⟩ := hx
  obtain ⟨hy,B,F,rfl⟩ := hy
  constructor
  · refine ⟨H.g.add_mem hx.skew (H.g.smul_mem _ (H.g.sub_mem hy.skew hx.skew)),fun x ↦ ?_⟩
    simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,map_add,map_sub,map_smulₛₗ,
      Complex.conj_ofReal,hx.real x,hy.real x]
  · have hs (w) : offDiagonal C D (A + (t : ℂ) • (B-A)) w =
        offDiagonal C D A w + (t : ℂ) • (offDiagonal C D B w - offDiagonal C D A w) := by
      apply sub_eq_zero.mp
      apply C.nondegenerate.2
      intro v
      simp only [map_sub,map_add,map_smul,offDiagonal_spec,LinearMap.add_apply,LinearMap.smul_apply,
        LinearMap.sub_apply,smul_eq_mul]
      ring
    refine ⟨A + (t : ℂ) • (B-A),T + (t : ℂ) • (F-T),?_⟩
    apply LinearMap.ext
    intro x
    simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,assemble,block_apply,hs,
      Prod.mk_add_mk,Prod.mk_sub_mk,Prod.smul_mk,sub_self,smul_zero,add_zero,Prod.mk.injEq,and_true]
    constructor <;> module

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] in
theorem same_source (ho : RealOrbit C N N') (hn : RealElement C N) (he : N^l = 0) :
    ∃ hn' : RealElement C N', N'^l = 0 ∧ point (hn'.read l) = point (hn.read l) := by
  obtain ⟨_,hg⟩ := ho
  exact ⟨hg.realElement hn,hg.nilpotent he,congrArg point (hg.read hn _ _).symm⟩

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] in
theorem same_bound (ho : RealOrbit C N N') (hn : RealElement C N) (he : N^l = 0) :
    finrank ℂ (radical C.B (ker N')) = finrank ℂ (radical C.B (ker N)) := by
  obtain ⟨hn',_,_⟩ := same_source ho hn he
  have hc := hn.read_columns he
  have hd : HasColumns N' (cols (hn.read l)) := fun i ↦ (ho.ranks i).symm.trans (hc i)
  rw [dim_radical_ker hn'.skew hd,dim_radical_ker hn.skew hc]

namespace WittData
variable (Z : WittData C D H)
include Z

theorem fibre_exists (hs : RowType C s 0) (hn : RealElement C N) (he : N^l = 0)
    (hk : 0 < finrank ℂ U) (hb : finrank ℂ (radical C.B (ker N)) ≤ finrank ℂ U) :
    ∃ X ∈ fibre C D H N, Sharp (orthogonal s) (finrank ℂ U) N X := by
  obtain ⟨L,hL⟩ := hn.slice hs
  obtain ⟨z,hz⟩ := (Z.permitted hs hn he hk hb).nonempty
  have hv : point (term s (finrank ℂ U) (hn.read l) z) ∈
      (inductionMap s (finrank ℂ U) (basis (hn.read l))).support := by
    rw [inductionMap_basis]
    exact SYD.mem_support.mpr ⟨z,hz,rfl⟩
  obtain ⟨A,T,hw,_⟩ := (Z.support_iff hs hn he hk hb hL).mp hv
  exact ⟨_,⟨hw.target,A,T,rfl⟩,hw.sharp⟩

theorem fibre_shape (hs : RowType C s 0) (hn : RealElement C N) (hc : HasColumns N xs)
    (hx : X ∈ fibre C D H N) :
    Sharp (orthogonal s) (finrank ℂ U) N X ↔
      HasColumns X (induceComplex s (finrank ℂ U) xs) := by
  obtain ⟨hx,_,_,rfl⟩ := hx
  exact Z.sharp_iff hs hn hc hx

end WittData
end BMSZ.Orbit.Parabolic
