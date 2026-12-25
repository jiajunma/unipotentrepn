import CombUnipotent.Orbit.Parabolic
import CombUnipotent.Classical.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # Regular forms and orthogonal complements in Appendix A -/

noncomputable section

namespace BMSZ.Orbit
open LinearMap Module

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

def radical (B : LinearMap.BilinForm ℂ V) (F : Submodule ℂ V) : Submodule ℂ V := F ⊓ B.orthogonal F

/-- The definition of regularity in A.2. The boolean is true in the symmetric case. -/
def RegularForm (o : Bool) (B : LinearMap.BilinForm ℂ V) (F : Submodule ℂ V) :=
  (B.restrict F).Nondegenerate ∨
    (o = false ∧ Odd (finrank ℂ F) ∧ finrank ℂ (radical B F) = 1)

theorem radical_eq_bot {B : LinearMap.BilinForm ℂ V} {F : Submodule ℂ V}
    (h : (B.restrict F).Nondegenerate) : radical B F = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  exact congrArg Subtype.val (h.2 ⟨x,hx.1⟩ (fun z ↦ hx.2 _ z.prop))

theorem skew_even [FiniteDimensional ℂ V] {B : LinearMap.BilinForm ℂ V} (h : B.Nondegenerate)
    (hs : ∀ x y, B x y = -B y x) : finrank ℂ V % 2 = 0 := by
  let b := finBasis ℂ V
  let M := B.toMatrix b
  have ht : M.transpose = -M := by
    ext i j
    simp only [M,Matrix.transpose_apply,BilinForm.toMatrix_apply,Matrix.neg_apply]
    exact hs _ _
  by_contra hn
  have ho : Odd (finrank ℂ V) := Nat.odd_iff.mpr (by omega)
  have hd := Matrix.det_transpose M
  rw [ht,Matrix.det_neg,Fintype.card_fin,ho.neg_one_pow,neg_one_mul,neg_eq_self] at hd
  exact (BilinForm.nondegenerate_iff_det_ne_zero b).mp h hd

theorem RegularForm.dim [FiniteDimensional ℂ V] {B : LinearMap.BilinForm ℂ V} {F : Submodule ℂ V}
    {o : Bool} (h : RegularForm o B F) (hs : o = false → ∀ x y, B x y = -B y x) :
    finrank ℂ (radical B F) = if o then 0 else finrank ℂ F % 2 := by
  rcases h with h|⟨rfl,ho,hr⟩
  · rw [radical_eq_bot h,finrank_bot]
    cases o with
    | true => rfl
    | false => exact (skew_even h (fun x y ↦ hs rfl x.val y.val)).symm
  · exact hr.trans (Nat.odd_iff.mp ho).symm

theorem orthogonal_sup (B : LinearMap.BilinForm ℂ V) (F G : Submodule ℂ V) :
    B.orthogonal (F ⊔ G) = B.orthogonal F ⊓ B.orthogonal G := by
  apply le_antisymm
  · exact le_inf (BilinForm.orthogonal_le le_sup_left) (BilinForm.orthogonal_le le_sup_right)
  · intro x hx y hy
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add,LinearMap.add_apply,hx.1 _ ha,hx.2 _ hb,add_zero]

theorem reflexive (C : ClassicalSpace V) : C.B.IsRefl := by
  intro x y h
  rw [C.B_swap x y,h,mul_zero]

theorem orthogonal_range {C : ClassicalSpace V} {N : Module.End ℂ V} (h : N ∈ C.g) :
    C.B.orthogonal (range N) = ker N := by
  ext v
  rw [BilinForm.mem_orthogonal_iff,mem_ker]
  constructor
  · intro hv
    apply C.nondegenerate.2
    intro x
    simpa only [hv _ ⟨x,rfl⟩,zero_add] using h x v
  · rintro hv _ ⟨x,rfl⟩
    simpa only [hv,map_zero,add_zero] using h x v

theorem orthogonal_ker [FiniteDimensional ℂ V] {C : ClassicalSpace V} {N : Module.End ℂ V}
    (h : N ∈ C.g) : C.B.orthogonal (ker N) = range N := by
  rw [← orthogonal_range h,BilinForm.orthogonal_orthogonal C.nondegenerate (reflexive C)]

/-- No Jordan basis or sl₂ triple is needed for the dimension in (A.6). -/
theorem dim_radical_ker [FiniteDimensional ℂ V] {C : ClassicalSpace V} {N : Module.End ℂ V}
    (h : N ∈ C.g) {xs : DualPart} (hc : HasColumns N xs) :
    finrank ℂ (radical C.B (ker N)) = second xs := by
  rw [radical,orthogonal_ker h,second,hc.height,column,pow_one]

namespace Parabolic

variable (P : Parabolic U V W) (C : ClassicalSpace V) (D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ)

/-- The form on the last block specified by (A.3)--(A.4). -/
def corner : LinearMap.BilinForm ℂ W := D.comp P.T

/-- Perfect pairing of E with E', the middle Lie algebra and the two
off-diagonal skew-adjointness conditions. -/
structure Compatible : Prop where
  perfect : ∀ u, (∀ w, D u w = 0) → u = 0
  dual : ∀ w, (∀ u, D u w = 0) → w = 0
  middle : P.N ∈ C.g
  adjoint : ∀ v w, D (P.A v) w + C.B v (P.S w) = 0
  corner : ∀ w z, D (P.T w) z + C.ε * D (P.T z) w = 0

/-- The form in the Witt decomposition (A.2). -/
def witt (x y : U × V × W) :=
  D x.1 y.2.2 + C.B x.2.1 y.2.1 + C.ε * D y.1 x.2.2

variable {P C D}

theorem Compatible.skew (h : P.Compatible C D) (x y : U × V × W) :
    witt C D (P.block x) y + witt C D x (P.block y) = 0 := by
  simp only [witt,block_apply,map_add,LinearMap.add_apply,map_zero,
    mul_zero,add_zero,zero_add,mul_add]
  rw [C.B_swap y.2.1 (P.S x.2.2)]
  linear_combination h.middle x.2.1 y.2.1 + h.adjoint x.2.1 y.2.2 +
    C.ε * h.adjoint y.2.1 x.2.2 + h.corner x.2.2 y.2.2

theorem Compatible.orthogonal_S (h : P.Compatible C D) :
    C.B.orthogonal (range P.S) = ker P.A := by
  ext x
  rw [BilinForm.mem_orthogonal_iff,mem_ker]
  constructor
  · intro hx
    apply h.perfect
    intro w
    have ha : C.B x (P.S w) = 0 := reflexive C _ _ (hx _ ⟨w,rfl⟩)
    simpa only [ha,add_zero] using h.adjoint x w
  · rintro hx _ ⟨w,rfl⟩
    apply reflexive C
    simpa only [hx,map_zero,LinearMap.zero_apply,zero_add] using h.adjoint x w

theorem Compatible.orthogonal_middle (h : P.Compatible C D) :
    C.B.orthogonal (range P.middle) = P.residual := by
  rw [range_middle,orthogonal_sup,orthogonal_range h.middle,h.orthogonal_S,residual]

/-- Extending the form by zero on a complement of ker S. -/
def Extended (P : Parabolic U V W) := ker P.S ⊔ ker P.T = ⊤

theorem Extended.test (he : P.Extended) {u : U} (hker : ∀ w ∈ ker P.S, D u w = 0)
    (hrest : ∀ w ∈ ker P.T, D u w = 0) : ∀ w, D u w = 0 := by
  intro w
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (show w ∈ ker P.S ⊔ ker P.T by
    rw [he]; trivial)
  rw [map_add,hker x hx,hrest y hy,add_zero]

theorem Compatible.corner_zero (h : P.Compatible C D) (x : W) {w : W} (hw : w ∈ ker P.T) :
    D (P.T x) w = 0 := by
  simpa only [mem_ker.mp hw,map_zero,LinearMap.zero_apply,mul_zero,add_zero] using h.corner x w

theorem Compatible.corner_radical (h : P.Compatible C D) (he : P.Extended) :
    radical (P.corner D) (ker P.S) = P.topKernel := by
  ext x
  constructor
  · rintro ⟨hx,hx'⟩
    refine ⟨hx,h.perfect _ (he.test ?_ (fun _ ↦ h.corner_zero x))⟩
    intro w hw
    have ha : D (P.T w) x = 0 := hx' w hw
    simpa only [ha,mul_zero,add_zero] using h.corner x w
  · rintro ⟨hx,hx'⟩
    exact ⟨hx,fun w _ ↦ h.corner_zero w hx'⟩

theorem Compatible.split (h : P.Compatible C D) (he : P.Extended)
    (hd : Disjoint (range P.N) (range P.S)) : P.Split := by
  refine ⟨hd,Submodule.disjoint_def.mpr ?_⟩
  rintro _ ⟨v,_,rfl⟩ ⟨w,_,hw⟩
  apply h.perfect
  apply he.test
  · intro y hy
    simpa only [mem_ker.mp hy,map_zero,add_zero] using h.adjoint v y
  · rw [← hw]; exact fun _ ↦ h.corner_zero w

variable [FiniteDimensional ℂ V]

theorem Compatible.range_middle (h : P.Compatible C D) :
    range P.middle = C.B.orthogonal P.residual := by
  rw [← h.orthogonal_middle,BilinForm.orthogonal_orthogonal C.nondegenerate (reflexive C)]

theorem Compatible.full (h : P.Compatible C D) (hi : Disjoint P.residual (range P.N)) :
    range P.middle ⊔ ker P.N = ⊤ := by
  have he : C.B.orthogonal (range P.middle ⊔ ker P.N) = ⊥ := by
    rw [orthogonal_sup,h.orthogonal_middle,orthogonal_ker h.middle,hi.eq_bot]
  rw [← BilinForm.orthogonal_orthogonal C.nondegenerate (reflexive C)
    (range P.middle ⊔ ker P.N),he,BilinForm.orthogonal_bot]

theorem Compatible.rank_tail (h : P.Compatible C D) (hi : Disjoint P.residual (range P.N))
    (i : ℕ) : powerRank P.block (i+3) = powerRank P.N (i+1) :=
  P.rank_higher (h.full hi) hi i

end Parabolic
end BMSZ.Orbit
