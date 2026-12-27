import CombUnipotent.Analysis.IntegralMarkTraceImage

/-! # The orthogonal projection and the compact kernel on the deleted subspace -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace.MomentTangent
open BMSZ.Analysis.SectionTen.Moment

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {p : Module.End ℂ V} {q : Module.End ℂ W}
  {U A : Submodule ℂ V} {Z : Submodule ℂ W}


def deleted (D : ClassicalSpace W) (f : V →ₗ[ℂ] W) :=
  D.k ⊓ ker (LinearMap.lcomp ℂ W f)

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem mem_deleted : q ∈ deleted D f ↔ q ∈ D.k ∧ ∀ x, q (f x) = 0 := by
  constructor
  · intro h
    exact ⟨h.1,fun x ↦ LinearMap.congr_fun (mem_ker.mp h.2) x⟩
  rintro ⟨hq,h⟩
  exact ⟨hq,mem_ker.mpr (LinearMap.ext h)⟩

omit [FiniteDimensional ℂ W] in
theorem deleted_range (h : q ∈ deleted D f) (y : W) :
    q y ∈ ker (C.bilAdjoint D f) := by
  rw [ker_adjoint]
  rintro _ ⟨x,rfl⟩
  simpa only [(mem_deleted.mp h).2,BilinForm.zero_left,zero_add] using h.1.1 (f x) y

variable (hk : ker f = ker (C.momentLeft D f))

def proj (hk : ker f = ker (C.momentLeft D f)) : Module.End ℂ W :=
  (ker (C.bilAdjoint D f)).projection _ (C.isCompl_range_ker_bilAdjoint D f hk).symm

omit [FiniteDimensional ℂ W]
include hk

theorem proj_mem (y : W) : proj hk y ∈ ker (C.bilAdjoint D f) :=
  ((ker (C.bilAdjoint D f)).projectionOnto _
    (C.isCompl_range_ker_bilAdjoint D f hk).symm y).prop

theorem proj_ker (y : W) (hy : y ∈ ker (C.bilAdjoint D f)) :
    proj hk y = y := Submodule.projection_apply_left _ ⟨y,hy⟩

theorem proj_zero (y : W) (hy : y ∈ range f) :
    proj hk y = 0 := Submodule.projection_apply_right _ ⟨y,hy⟩

theorem proj_symm (x y : W) : D.B (proj hk x) y = D.B x (proj hk y) := by
  have h (x : W) (hx : x ∈ range f) (y : W) (hy : y ∈ ker (C.bilAdjoint D f)) :
      D.B x y = 0 := by
    rw [ker_adjoint] at hy
    exact BilinForm.mem_orthogonal_iff.mp hy _ hx
  have hs := Submodule.codisjoint_iff_exists_add_eq.mp
    (C.isCompl_range_ker_bilAdjoint D f hk).codisjoint
  obtain ⟨x,a,hx,ha,rfl⟩ := hs x
  obtain ⟨y,b,hy,hb,rfl⟩ := hs y
  rw [map_add (proj hk),map_add (proj hk),proj_zero hk _ hx,proj_zero hk _ hy,
    proj_ker hk _ ha,proj_ker hk _ hb,zero_add,zero_add,
    BilinForm.add_right,BilinForm.add_left,h _ hx _ hb,(reflexive D) _ _ (h _ hy _ ha)]

theorem proj_commutes {u : Module.End ℂ W}
    (hu : Preserves u (range f)) (hv : Preserves u (ker (C.bilAdjoint D f))) (x : W) :
    proj hk (u x) = u (proj hk x) := by
  obtain ⟨x,a,hx,ha,rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp
    (C.isCompl_range_ker_bilAdjoint D f hk).codisjoint x
  rw [map_add u,map_add (proj hk),map_add (proj hk),proj_zero hk _ (hu x hx),
    proj_zero hk _ hx,proj_ker hk _ (hv a ha),proj_ker hk _ ha,zero_add,zero_add]

theorem proj_grade (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (x : W) : proj hk (D.S x) = D.S (proj hk x) := by
  apply proj_commutes hk (u := D.S) (fun _ hx ↦ C.grading_mem_range D f hd hf hx)
  intro y hy
  rw [mem_ker,← (C.mem_polarization_iff_adjoint D hd f).mp hf,mem_ker.mp hy,map_zero]

theorem proj_block (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hq : q ∈ D.k) : proj hk * q * proj hk ∈ deleted D f := by
  rw [mem_deleted,D.mem_k]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x y
    simp only [mul_apply_eq_comp]
    rw [proj_symm,← proj_symm hk x]
    exact hq.1 _ _
  · ext x
    simp only [theta_apply,mul_apply_eq_comp,proj_grade hk hd hf,← commutes_grading hq,D.S_sq]
  · intro x
    simp only [mul_apply_eq_comp,proj_zero hk (f x) ⟨x,rfl⟩,map_zero]

theorem proj_deleted (hq : q ∈ deleted D f) : proj hk * q = q ∧ q * proj hk = q := by
  constructor
  · exact LinearMap.ext fun x ↦ proj_ker hk _ (deleted_range hq x)
  ext y
  obtain ⟨x,a,hx,ha,rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp
    (C.isCompl_range_ker_bilAdjoint D f hk).codisjoint y
  obtain ⟨x,rfl⟩ := hx
  rw [mul_apply_eq_comp,map_add (proj hk),proj_zero hk _ ⟨x,rfl⟩,proj_ker hk _ ha,zero_add,
    map_add,(mem_deleted.mp hq).2 x,zero_add]

end BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
