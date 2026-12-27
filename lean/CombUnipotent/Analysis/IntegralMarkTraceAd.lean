import CombUnipotent.Analysis.IntegralMarkTraceBasic

/-! # Trace-free adjoint actions on nondegenerate subspaces -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace.MomentTangent
open BMSZ.Analysis.SectionTen.Moment

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {p : Module.End ℂ V} {q : Module.End ℂ W}
  {U A : Submodule ℂ V} {Z : Submodule ℂ W}


def ad (p : Module.End ℂ V) : Module.End ℂ (Module.End ℂ V) where
  toFun x := p*x-x*p
  map_add' x y := by simp only [mul_add,add_mul]; abel
  map_smul' a x := by simp only [RingHom.id_apply,mul_smul_comm,smul_mul_assoc,smul_sub]

def matrixPair (T : Submodule ℂ (Module.End ℂ V)) : LinearMap.BilinForm ℂ T where
  toFun x :=
    { toFun y := LinearMap.trace ℂ V (x.val * y.val)
      map_add' _ _ := by rw [Submodule.coe_add,mul_add,map_add]
      map_smul' _ _ := by rw [Submodule.coe_smul,mul_smul_comm,map_smul]; rfl }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    exact (congrArg (LinearMap.trace ℂ V) (add_mul x.val y.val z.val)).trans (map_add _ _ _)
  map_smul' a x := by
    apply LinearMap.ext
    intro z
    exact (congrArg (LinearMap.trace ℂ V) (smul_mul_assoc a x.val z.val)).trans (map_smul _ _ _)

def Perfect (T : Submodule ℂ (Module.End ℂ V)) :=
  ∀ x ∈ T, (∀ y ∈ T, LinearMap.trace ℂ V (y*x) = 0) → x = 0

theorem trace_ad {T : Submodule ℂ (Module.End ℂ V)} (h : Perfect T)
    (hp : Preserves (ad p) T) : tr (ad p) T = 0 := by
  rw [hp.trace]
  have hb : (matrixPair T).Nondegenerate := by
    constructor
    · intro x hx
      apply Subtype.ext
      apply h x.val x.prop
      intro y hy
      rw [trace_mul_comm]
      exact hx ⟨y,hy⟩
    · intro x hx
      exact Subtype.ext (h _ x.prop (fun y hy ↦ hx ⟨y,hy⟩))
  apply trace_orthogonal _ hb
  intro x y
  change LinearMap.trace ℂ V ((p*x.val-x.val*p)*y.val) +
    LinearMap.trace ℂ V (x.val*(p*y.val-y.val*p)) = 0
  rw [sub_mul,mul_sub,map_sub,map_sub,mul_assoc,mul_assoc,trace_mul_comm ℂ p]
  simp only [mul_assoc]
  abel

theorem compact_perfect (C : ClassicalSpace V) : Perfect C.k := by
  intro x hx hz
  by_contra hn
  have hu := C.trace_cartan_neg hx.1 hn
  have hσ : C.sigma x ∈ C.k := C.mem_k.mpr ⟨C.sigma_mem_g hx.1,by
    rw [← C.sigma_theta,(C.mem_k.mp hx).2]⟩
  rw [(C.mem_k.mp hσ).2,hz _ hσ,Complex.zero_re] at hu
  exact lt_irrefl _ hu

omit [FiniteDimensional ℂ V] in
theorem ad_k (hp : p ∈ C.k) : Preserves (ad p) C.k := fun _ h ↦ C.lie_mem_k hp h

theorem trace_compact (hp : p ∈ C.k) : tr (ad p) C.k = 0 :=
  trace_ad (compact_perfect C) (ad_k hp)

def central (C : ClassicalSpace V) (x : Module.End ℂ V) := C.k ⊓ ker (ad x)

omit [FiniteDimensional ℂ V] in
theorem mem_central {x : Module.End ℂ V} :
    p ∈ central C x ↔ p ∈ C.k ∧ Commute p x := by
  change p ∈ C.k ∧ p ∈ ker (ad x) ↔ _
  rw [mem_ker]
  exact and_congr_right fun _ ↦ (sub_eq_zero.trans eq_comm)

omit [FiniteDimensional ℂ V] in
theorem central_ad {x : Module.End ℂ V} (hp : p ∈ central C x) : Preserves (ad p) (central C x) := by
  intro y hy
  rw [mem_central] at hp hy ⊢
  exact ⟨C.lie_mem_k hp.1 hy.1, (hp.2.mul_left hy.2).sub_left (hy.2.mul_left hp.2)⟩

end BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
