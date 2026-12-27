import CombUnipotent.MYD.StarMarkCoefficient
import CombUnipotent.Analysis.IntegralMarkTraceDeck

/-! # The alternating isometry determinant via transvections -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace.MomentTangent
open BMSZ.Analysis.SectionTen.Moment

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {p : Module.End ℂ V} {q : Module.End ℂ W}
  {U A : Submodule ℂ V} {Z : Submodule ℂ W}


variable {B : LinearMap.BilinForm ℂ V}

def linearFixed (p : Module.End ℂ V) := ker (p - LinearMap.id)

omit [FiniteDimensional ℂ V] in
theorem mem_linearFixed {x : V} : x ∈ linearFixed p ↔ p x = x := by
  rw [linearFixed,mem_ker,LinearMap.sub_apply,id_apply,sub_eq_zero]

omit [FiniteDimensional ℂ V] in
theorem skew_diag (hb : ∀ x y, B x y = -B y x) (x : V) : B x x = 0 := by
  have he := (hb x x).symm
  rwa [neg_eq_self] at he

theorem transvection (hb : ∀ x y, B x y = -B y x)
    (hp : ∀ x y, B (p x) (p y) = B x y)
    {v : V} (hv : B (p v) v ≠ 0) :
    ∃ z : Module.End ℂ V, (∀ x y, B (z x) (z y) = B x y) ∧
      LinearMap.det z = LinearMap.det p ∧ linearFixed p < linearFixed z := by
  let u := v - p v
  let π := B u
  have hπ : π (p v) ≠ 0 := by
    change B (v - p v) (p v) ≠ 0
    rw [BilinForm.sub_left,skew_diag hb,sub_zero,hb v (p v)]
    exact neg_ne_zero.mpr hv
  let c := (π (p v))⁻¹
  let t : Module.End ℂ V := LinearMap.id + c • π.smulRight u
  have ht (x : V) : t x = x + (c * π x) • u := by
    rw [mul_smul]
    rfl
  have he : LinearMap.det t = 1 := by
    have hs : Function.Surjective π := fun a ↦ ⟨(a / π (p v)) • p v,by
      rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hπ]⟩
    have hu : π u = 0 := skew_diag hb u
    have h := det_exact π hs rfl t LinearMap.id LinearMap.id
      (fun x ↦ by rw [ht,mem_ker.mp x.prop,mul_zero,zero_smul,add_zero]; rfl)
      (fun x ↦ by rw [id_apply,ht,map_add,map_smul,hu,smul_zero,add_zero])
    rwa [det_id,det_id,mul_one] at h
  have hi (x y : V) : B (t x) (t y) = B x y := by
    rw [ht,ht,BilinForm.add_left,BilinForm.add_right,BilinForm.add_right,BilinForm.smul_right,
      BilinForm.smul_right,BilinForm.smul_left,BilinForm.smul_left,skew_diag hb,
      hb x u]
    unfold π
    ring
  refine ⟨t ∘ₗ p,fun x y ↦ (hi _ _).trans (hp x y),by rw [det_comp,he,one_mul],?_,?_⟩
  · intro x hx
    rw [mem_linearFixed] at hx ⊢
    have hz : π x = 0 := by
      change B (v - p v) x = 0
      rw [BilinForm.sub_left,← hp v x,hx,sub_self]
    rw [comp_apply,hx,ht,hz,mul_zero,zero_smul,add_zero]
  intro h
  have hm : v ∈ linearFixed (t ∘ₗ p) := by
    rw [mem_linearFixed,comp_apply,ht,show c*π (p v) = 1 from inv_mul_cancel₀ hπ,one_smul]
    exact add_sub_cancel _ _
  exact hv (by rw [mem_linearFixed.mp (h hm),skew_diag hb])

theorem skew_involution (h : B.Nondegenerate) (hb : ∀ x y, B x y = -B y x)
    (hp : ∀ x y, B (p x) (p y) = B x y) (hv : ∀ x, B (p x) x = 0) :
    LinearMap.det p = 1 := by
  have hs (x y : V) : B (p x) y = B x (p y) := by
    have hx := hv (x+y)
    rw [map_add p,BilinForm.add_left,BilinForm.add_right,BilinForm.add_right,hv,hv,
      hb (p y) x,zero_add,add_zero,← sub_eq_add_neg] at hx
    exact sub_eq_zero.mp hx
  have hh (x : V) : p (p x) = x := by
    apply sub_eq_zero.mp
    apply h.1
    intro y
    rw [BilinForm.sub_left,hs,hp,sub_self]
  let A := linearFixed p
  let U := linearFixed (-p)
  have ha (x : V) (hx : x ∈ A) : p x = x := mem_linearFixed.mp hx
  have hu (x : V) (hx : x ∈ U) : p x = -x :=
    neg_eq_iff_eq_neg.mp (mem_linearFixed.mp hx)
  have hc : IsCompl A U := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx hy
      exact (smul_eq_zero.mp (show (2:ℂ) • x = 0 by
        rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr ((ha x hx).symm.trans (hu x hy)))).resolve_left two_ne_zero
    rw [Submodule.codisjoint_iff_exists_add_eq]
    intro x
    refine ⟨(2⁻¹:ℂ) • (x + p x),(2⁻¹:ℂ) • (x - p x),?_,?_,?_⟩
    · rw [mem_linearFixed,map_smul,map_add,hh,add_comm]
    · rw [mem_linearFixed,LinearMap.neg_apply,map_smul,map_sub,hh,← smul_neg,neg_sub]
    · rw [← smul_add,add_add_sub_cancel,← two_smul ℂ,inv_smul_smul₀ two_ne_zero]
  have hz (x : V) (hx : x ∈ U) (y : V) (hy : y ∈ A) : B x y = 0 := by
    have h := hs x y
    rw [ha _ hy,hu _ hx,BilinForm.neg_left,neg_eq_self] at h
    exact h
  have hr (x : U) (hx : ∀ y : U, B x.val y.val = 0) : x = 0 := by
    apply Subtype.ext
    apply h.1
    intro y
    obtain ⟨y,z,hy,hy',rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hc.codisjoint y
    rw [BilinForm.add_right,hz _ x.prop _ hy,hx ⟨z,hy'⟩,add_zero]
  have hU : (B.restrict U).Nondegenerate :=
    ⟨hr,fun x hx ↦ hr x (fun y ↦ by
      rw [hb]; exact neg_eq_zero.mpr (hx y))⟩
  have he := Nat.even_iff.mpr (skew_even hU (fun x y ↦ hb x.val y.val))
  have ht : Preserves p A := fun x hx ↦ (ha _ hx).symm ▸ hx
  have ht' : Preserves p U := fun x hx ↦ (hu _ hx).symm ▸ U.neg_mem hx
  have eA : restricted ht = LinearMap.id := LinearMap.ext fun x ↦ Subtype.ext (ha x x.prop)
  have eU : restricted ht' = (-1:ℂ) • LinearMap.id :=
    LinearMap.ext fun x ↦ Subtype.ext ((hu x x.prop).trans (neg_one_smul ℂ x.val).symm)
  rw [det_eq_det_restrict_mul_of_isCompl hc ht ht']
  change LinearMap.det (restricted ht) * LinearMap.det (restricted ht') = 1
  rw [eA,eU,det_id,det_smul,det_id,he.neg_one_pow,one_mul,one_mul]

theorem alternating_det (h : B.Nondegenerate) (hb : ∀ x y, B x y = -B y x)
    (hp : ∀ x y, B (p x) (p y) = B x y) : LinearMap.det p = 1 := by
  suffices aux : ∀ n : ℕ, ∀ p : Module.End ℂ V, (∀ x y, B (p x) (p y) = B x y) →
      finrank ℂ V ≤ finrank ℂ (linearFixed p) + n → LinearMap.det p = 1 from
    aux _ p hp (Nat.le_add_left _ _)
  intro n
  induction n with
  | zero =>
    intro z hz hn
    have he : linearFixed z = ⊤ := Submodule.eq_top_of_finrank_eq
      (by have := Submodule.finrank_le (linearFixed z); omega)
    rw [show z = LinearMap.id from LinearMap.ext (fun x ↦ mem_linearFixed.mp
      (show x ∈ linearFixed z by rw [he]; exact Submodule.mem_top)),det_id]
  | succ n ih =>
    intro z hz hn
    by_cases hv : ∀ x, B (z x) x = 0
    · exact skew_involution h hb hz hv
    push Not at hv
    obtain ⟨v,hv⟩ := hv
    obtain ⟨w,hw,he,hs⟩ := transvection hb hz hv
    rw [← he]
    exact ih _ hw (by have := Submodule.finrank_lt_finrank_of_lt hs; omega)

end BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
