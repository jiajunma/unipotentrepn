import CombUnipotent.Analysis.IntegralLeviReflect

/-! # Constant value of every character on reflections of one grade -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Graded
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}


open SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

open StringSpace OrthogonalFamily

open scoped Classical
variable {l : ℕ} {A : StringFamily C l} {k : Kind}

namespace Levi
open BMSZ.Analysis.SectionTen.Moment
variable {B : Subgroup (V ≃ₗ[ℂ] V)}
  {χ θ : C.complexK →* ℂ} {p q : C.complexK}
variable {v w z : V} {a b c : ℂ}
  (hd : C.d = 1) (hg : C.S v = a • v)
variable (hε : C.ε = 1) (hv : C.B v v ≠ 0)

theorem move (h : C.S (v-w) = a • (v-w)) (e : C.B v v = C.B w w)
    (hz : C.B (v-w) (v-w) ≠ 0) :
    (reflect hd hε h hz).val v = w := by
  have he : -2 / C.B (v-w) (v-w) * C.B (v-w) v = -1 := by
    rw [div_mul_eq_mul_div,div_eq_iff hz,BilinForm.sub_left,BilinForm.sub_right,
      BilinForm.sub_left,BilinForm.sub_left,symmetric hε w v,e]
    ring
  rw [reflect_apply,he,neg_one_smul,neg_sub,add_sub_cancel]

include hd hε hg hv in
theorem reflect_constant (χ : C.complexK →* ℂ) (hw : C.B w w ≠ 0)
    (hu : C.S w = a • w) :
    χ (reflect hd hε hg hv) = χ (reflect hd hε hu hw) := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (C.B v v / C.B w w) (by decide : 0 < 2)
  have hcn : c ≠ 0 := by
    intro h
    have h' := div_ne_zero hv hw
    exact h' (by rw [← hc,h];simp)
  have he : C.B v v = C.B (c • w) (c • w) := by
    rw [BilinForm.smul_left,BilinForm.smul_right,← mul_assoc,← pow_two,hc,div_mul_cancel₀ _ hw]
  have aux (z : ℂ) (hz : z ≠ 0) (he : C.B v v = C.B (z • w) (z • w))
      (hn : C.B (v-z • w) (v-z • w) ≠ 0) :
      χ (reflect hd hε hg hv) = χ (reflect hd hε hu hw) := by
    have hu' : C.S (v-z • w) = a • (v-z • w) := by
      rw [map_sub,map_smul,hg,hu,smul_sub,smul_comm z a]
    exact reflect_conj hd hg hε hv χ _ hw hu hz (move hd hε hu' he hn)
  by_cases h : C.B (v-c • w) (v-c • w) = 0
  · apply aux (-c) (neg_ne_zero.mpr hcn)
    · rw [neg_smul,BilinForm.neg_left,BilinForm.neg_right,neg_neg,← he]
    intro hz
    rw [neg_smul,sub_neg_eq_add,BilinForm.add_left,BilinForm.add_right,
      BilinForm.add_right,← he] at hz
    rw [BilinForm.sub_left,BilinForm.sub_right,BilinForm.sub_right,← he] at h
    apply hv
    linear_combination (h+hz)/4
  exact aux c hcn he h

include hd hε in
theorem choose_power (χ : C.complexK →* ℂ) (a : ℂ) :
    ∃ j : ℤ, ∀ (v : V) (hg : C.S v = a • v) (hv : C.B v v ≠ 0),
      χ (reflect hd hε hg hv) = (-1:ℂ)^j := by
  by_cases he : ∃ v, C.S v = a • v ∧ C.B v v ≠ 0
  · obtain ⟨w,hu,hw⟩ := he
    obtain ⟨j,hj⟩ : ∃ j : ℤ, χ (reflect hd hε hu hw) = (-1:ℂ)^j := by
      rcases reflect_value hd hu hε hw χ with h|h
      · exact ⟨0,by rw [h,zpow_zero]⟩
      exact ⟨1,by rw [h,zpow_one]⟩
    exact ⟨j,fun _ hg hv ↦ (reflect_constant hd hg hε hv χ hw hu).trans hj⟩
  exact ⟨0,fun v hg hv ↦ (he ⟨v,hg,hv⟩).elim⟩

def pairDet (C : ClassicalSpace V) (j k : ℤ) := powerDet C 1 j * powerDet C (-1) k

include hd hε in
theorem choose_pair (χ : C.complexK →* ℂ) :
    ∃ j k : ℤ, ∀ (a : ℂ), a = 1 ∨ a = -1 → ∀ (v : V) (hg : C.S v = a • v)
      (hv : C.B v v ≠ 0), χ (reflect hd hε hg hv) = pairDet C j k (reflect hd hε hg hv) := by
  obtain ⟨j,hj⟩ := choose_power hd hε χ 1
  obtain ⟨k,hk⟩ := choose_power hd hε χ (-1)
  refine ⟨j,k,?_⟩
  intro a ha v hg hv
  change _ = gradeDet C _ 1 ^ j * gradeDet C _ (-1) ^ k
  rw [reflect_grade,reflect_grade]
  have h₀ : (1 : ℂ) ≠ -1 := by norm_num
  rcases ha with rfl|rfl
  · simpa [h₀] using hj v hg hv
  · simpa [Ne.symm h₀] using hk v hg hv

end Levi

end BMSZ.ClassicalSpace.PolarOrbit.Graded
