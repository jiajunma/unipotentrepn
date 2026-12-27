import CombUnipotent.Analysis.IntegralLeviLinear

/-! # Homogeneous reflections of one grade have identical projective image -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal Graded BMSZ.Orbit.MYD _root_.ILS
open scoped Classical Topology
open Filter
universe u
variable {G V W Y : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {x : Module.End ℂ V}
  {Ω : Set ℂ} {f g : ℂ → ℂ} {a b : ℂ} {ι : Type*}

open Graded.Levi
variable {l : ℕ} {D : StringFamily C l} (H : Frame D)
  {U : Type*} [Group U] {χ : C.complexK →* U}
  {v w z y : V} {g : V ≃ₗ[ℂ] V} {p q : C.complexK}

namespace CayleyTrivial
variable (hd : C.d = 1) (hε : C.ε = 1)
    (hg : C.S v = a • v) (hv : C.B v v ≠ 0)
    (hu : C.S w = b • w) (hw : C.B w w ≠ 0)

theorem reflection_pair (h : C.B v w ≠ 0) :
    NoMinus ((reflect hd hε hg hv * reflect hd hε hu hw).val) := by
  intro x hx
  let p := reflect hd hε hg hv
  let q := reflect hd hε hu hw
  have he : q.val x = -p.val x := by
    have h₀ : p.val (p.val (q.val x)) = q.val x :=
      congrArg (fun g : C.complexK ↦ g.val (q.val x)) (reflect_square hd hg hε hv)
    rw [← h₀,show p.val (q.val x) = -x from hx,map_neg]
  have h₁ := congrArg (C.B v) he
  rw [reflect_apply,reflect_apply,map_add,map_neg,map_add,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul] at h₁
  have hx' : C.B w x = 0 := by
    apply (mul_eq_zero.mp (show -2 / C.B w w * C.B w x = 0 from ?_)).resolve_left
    · exact div_ne_zero (by norm_num) hw
    apply (mul_eq_zero.mp (show -2 / C.B w w * C.B w x * C.B v w = 0 from ?_)).resolve_right h
    rw [mul_right_comm (-2 / C.B v v),div_mul_cancel₀ _ hv] at h₁
    linear_combination h₁
  rw [reflect_apply,reflect_apply,hx',mul_zero,zero_smul,add_zero] at he
  have hh := congrArg (C.B w) he
  rw [map_neg,map_add,map_smul,smul_eq_mul,symmetric hε w v,hx',zero_add,eq_neg_iff_add_eq_zero,
    zero_add] at hh
  rw [(mul_eq_zero.mp hh).resolve_right h,zero_smul,add_zero] at he
  exact NoMinus.one x he

theorem reflection_same (h : CayleyTrivial χ) (h' : C.B v w ≠ 0) :
    χ (reflect hd hε hg hv) = χ (reflect hd hε hu hw) := by
  apply mul_right_cancel (b := χ (reflect hd hε hu hw))
  rw [← map_mul,← map_mul,reflect_square,map_one]
  exact h _ (reflection_pair hd hε hg hv hu hw h')

theorem reflection_grade (h : CayleyTrivial χ) (hu : C.S w = a • w) (hw : C.B w w ≠ 0) :
    χ (reflect hd hε hg hv) = χ (reflect hd hε hu hw) := by
  by_cases hn : C.B v w = 0
  · obtain ⟨c,hc,hm⟩ : ∃ c : ℂ, c ≠ 0 ∧ C.B v v + c*c*C.B w w ≠ 0 := by
      by_cases e : C.B v v + 1*1*C.B w w = 0
      · exact ⟨2,two_ne_zero,fun h ↦ hw (by linear_combination (h-e)/3)⟩
      exact ⟨1,one_ne_zero,e⟩
    have he' : C.S (v+c • w) = a • (v+c • w) := by
      rw [map_add,map_smul,hg,hu,smul_comm c a,smul_add]
    have he : C.B (v+c • w) (v+c • w) ≠ 0 := by
      rw [BilinForm.add_left,BilinForm.add_right,BilinForm.add_right,
        BilinForm.smul_left,BilinForm.smul_left,BilinForm.smul_right,BilinForm.smul_right,
        symmetric hε w v,hn,mul_zero,zero_add,add_zero,← mul_assoc]
      exact hm
    have h₁ : C.B v (v+c • w) ≠ 0 := by
      rw [map_add,map_smul,smul_eq_mul,hn,mul_zero,add_zero]
      exact hv
    have h₂ : C.B (v+c • w) w ≠ 0 := by
      rw [BilinForm.add_left,BilinForm.smul_left,hn,zero_add]
      exact mul_ne_zero hc hw
    exact (reflection_same hd hε hg hv he' he h h₁).trans (reflection_same hd hε he' he hu hw h h₂)
  exact reflection_same hd hε hg hv hu hw h hn

end CayleyTrivial

end BMSZ.Analysis.SectionTen.Moment.Cycle
