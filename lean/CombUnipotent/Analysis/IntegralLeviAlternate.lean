import CombUnipotent.Analysis.IntegralLeviBlock

/-! # Triviality on alternating multiplicity factors -/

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
variable (hd : C.d = 1) (hg : C.S v = a • v) (hε : C.ε = -1)

include hd hε hg in
theorem shear_trivial (h : CayleyTrivial χ) (c : ℂ) : χ (shear hd hε hg c) = 1 := by
  apply h
  apply NoMinus.unipotent
  refine ⟨2,?_⟩
  rw [pow_two]
  apply LinearMap.ext
  intro x
  let q := shear hd hε hg c
  change q.val (q.val x - x) - (q.val x - x) = 0
  rw [shear_apply,shear_apply,map_sub,map_add,map_smul,smul_eq_mul,alternating hε,
    mul_zero,add_zero,sub_self,mul_zero,zero_smul,add_zero,sub_self]

include hd hε hg in
theorem shear_first (p : C.complexK) (h : CayleyTrivial χ)
    (ha : a = 1 ∨ a = -1) (hn : p.val v ≠ v) :
    ∃ q : C.complexK, χ q = 1 ∧ fixed p ≤ fixed (q*p) ∧ C.B ((q*p).val v) v ≠ 0 := by
  by_cases he : C.B (p.val v) v = 0
  · obtain ⟨w,hw,hv,hv',hs⟩ := moving_dual hg p ha hn
    refine ⟨shear hd hε hw 1,shear_trivial hd hw hε h _,?_,?_⟩
    · intro x hx
      rw [mem_fixed]
      change (shear hd hε hw 1).val (p.val x) = x
      rw [shear_apply,mem_fixed.mp hx,hs x hx,mul_zero,zero_smul,add_zero]
    change C.B ((shear hd hε hw 1).val (p.val v)) v ≠ 0
    rw [shear_apply,BilinForm.add_left,he,zero_add,BilinForm.smul_left,one_mul]
    exact mul_ne_zero hv hv'
  exact ⟨1,map_one _,by rw [one_mul],by rw [one_mul];exact he⟩

include hd hε hg in
theorem shear_last (p : C.complexK) (h : CayleyTrivial χ) (hn : C.B (p.val v) v ≠ 0) :
    ∃ q : C.complexK, χ q = 1 ∧ fixed p < fixed (q*p) := by
  have h₀ : C.B (p.val v - v) (p.val v) ≠ 0 := by
    rw [BilinForm.sub_left,alternating hε,C.B_swap (p.val v) v,hε,neg_one_mul,zero_sub,neg_neg]
    exact hn
  let c := -1 / C.B (p.val v - v) (p.val v)
  let q := shear hd hε (diff_grade hg p) c
  have hv : v ∈ fixed (q*p) := by
    rw [mem_fixed]
    change q.val (p.val v) = v
    rw [shear_apply,div_mul_cancel₀ _ h₀,neg_one_smul,neg_sub,add_sub_cancel]
  refine ⟨q,shear_trivial hd _ hε h _,lt_of_le_of_ne ?_ ?_⟩
  · intro x hx
    rw [mem_fixed]
    change q.val (p.val x) = x
    rw [shear_apply,mem_fixed.mp hx,dual_fixed p v x hx,mul_zero,zero_smul,add_zero]
  intro he
  rw [← he] at hv
  exact hn (by rw [mem_fixed.mp hv,alternating hε])

include hd hε in
theorem alternating_trivial (h : CayleyTrivial χ) (p) : χ p = 1 := by
  refine by_increase fixed ?_ p
  intro p
  rcases fixed_or_move p with h₀|⟨v,a,ha,hg,hn⟩
  · left;rw [h₀,map_one]
  obtain ⟨q,hq,hl,hb⟩ := shear_first hd hg hε p h ha hn
  obtain ⟨z,hz,hu⟩ := shear_last hd hg hε (q*p) h hb
  exact Or.inr ⟨z*q,by rw [map_mul,hz,hq,mul_one],
    by rw [mul_assoc];exact lt_of_le_of_lt hl hu⟩

end CayleyTrivial

end BMSZ.Analysis.SectionTen.Moment.Cycle
