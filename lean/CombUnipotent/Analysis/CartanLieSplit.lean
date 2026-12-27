import CombUnipotent.Analysis.CartanLieCentral

/-! # The four summands of the real root decomposition -/

noncomputable section
namespace BMSZ.Analysis.Polar.Lie
open ClassicalSpace RootDensity
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V}

variable {R : Signature} {H : Seed C R} {χ : Coord R.rank → ℝ}
  {A : Module.End ℂ V}

namespace Positive
variable (P : Positive H)

def join (x y : Pos R) (z : central H) (v : Coord R.rank) :=
  P.sum x + C.theta (P.sum y) + z.val + gen H v

theorem join_mem (x y z v) : P.join x y z v ∈ real C :=
  (real C).add_mem ((real C).add_mem
    ((real C).add_mem (P.sum_mem x) (theta_real (P.sum_mem y))) z.property.1) (gen_real H v)

theorem theta_join (x y z v) : C.theta (P.join x y z v) = P.join y x z (-v) := by
  rw [join,join,map_add,map_add,map_add,C.theta_sq,z.property.2.1,gen_theta,map_neg,
    add_comm (C.theta (P.sum x))]

theorem inject {x y z v} (h : P.join x y z v = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ v = 0 := by
  have h' := congrArg C.theta h
  rw [theta_join,map_zero] at h'
  have he : P.minus (x - y) + gen H (v + v) = 0 := by
    rw [minus_apply,map_sub,map_sub,map_add]
    rw [join] at h
    rw [join,map_neg] at h'
    calc
      _ = (P.sum x + C.theta (P.sum y) + z.val + gen H v) -
          (P.sum y + C.theta (P.sum x) + z.val + -gen H v) := by abel
      _ = 0 := by rw [h,h',sub_zero]
  obtain ⟨hxy,hv⟩ := P.independent _ _ he
  have hx := sub_eq_zero.mp hxy
  have hv' : v = 0 := (smul_eq_zero.mp ((two_smul ℝ v).trans hv)).resolve_left two_ne_zero
  rw [join,hx,hv',map_zero,add_zero,← plus_apply] at h
  obtain ⟨hy,hz⟩ := P.plus_independent z h
  exact ⟨hx.trans hy,hy,hz,hv'⟩

theorem onto [FiniteDimensional ℂ V] (hs : Small C R) (h : A ∈ real C) :
    ∃ x y z v, P.join x y z v = A := by
  let B := (2:ℝ)⁻¹ • A
  have hB : B ∈ real C := (real C).smul_mem _ h
  have he : B + B = A := by
    rw [← two_smul ℝ]
    exact smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0) A
  have hp : B - C.theta B ∈ noncompact C :=
    ⟨(real C).sub_mem hB (theta_real hB),by rw [map_sub,C.theta_sq,neg_sub]⟩
  obtain ⟨x,v,hx⟩ := P.split hs hp
  obtain ⟨y,z,hy⟩ := P.split_compact hs ((real C).add_mem hB (theta_real hB))
    (by rw [map_add,C.theta_sq,add_comm])
  refine ⟨y+x,y-x,z,v,?_⟩
  calc
    _ = (P.plus y + z.val) + (P.minus x + gen H v) := by
      rw [join,plus_apply,minus_apply,map_add,map_sub,map_sub]
      abel
    _ = B + B := by rw [hx,hy]; abel
    _ = A := he

theorem scales (x : Pos R) (t : Coord R.rank) :
    P.sum x * H.scale t =
      H.scale t * P.sum (fun i ↦ Real.exp (R.rootVal t i) * x i) := by
  change (∑ i, x i • P.e i) * _ = _ * ∑ i, (Real.exp (R.rootVal t i) * x i) • P.e i
  rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mul_assoc,(P.acts i) t,mul_smul,mul_smul_comm,mul_smul_comm]
  rw [smul_comm (x i),← IsScalarTower.algebraMap_smul ℂ (Real.exp (R.rootVal t i))]
  rfl

theorem scales_theta (x : Pos R) (t : Coord R.rank) :
    C.theta (P.sum x) * H.scale t =
      H.scale t * C.theta (P.sum (fun i ↦ Real.exp (-R.rootVal t i) * x i)) := by
  change C.theta (∑ i, x i • P.e i) * _ = _ * C.theta (∑ i, (Real.exp (-R.rootVal t i) * x i) • P.e i)
  rw [map_sum,map_sum,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.map_smul_of_tower,LinearMap.map_smul_of_tower,
    smul_mul_assoc,(P.theta_acts i) t,mul_smul,mul_smul_comm,mul_smul_comm]
  rw [smul_comm (x i),← IsScalarTower.algebraMap_smul ℂ (Real.exp (-R.rootVal t i))]
  rfl

theorem scales_join (x y z v t) :
    P.join x y z v * H.scale t = H.scale t *
      P.join (fun i ↦ Real.exp (R.rootVal t i) * x i)
        (fun i ↦ Real.exp (-R.rootVal t i) * y i) z v := by
  have hz := central_acts z t
  have hv := gen_acts H v t
  simp only [Pi.zero_apply,Real.exp_zero,Complex.ofReal_one,one_smul] at hz hv
  simp only [join,add_mul,mul_add,P.scales x,P.scales_theta y,hz,hv]

end Positive
end BMSZ.Analysis.Polar.Lie
