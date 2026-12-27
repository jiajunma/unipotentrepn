import CombUnipotent.Analysis.PrincipalWittRankCartan
import CombUnipotent.Analysis.PrincipalWittTrace

/-! # Identification of the AN radial variable with the Cartan parameter -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt
open Real Polar

theorem frobenius_an (A : Space →ₗ[ℝ] Space) (t : ℝ) (x : Quat) (z : ℝ)
    (h : ∀ v, A v = diagonal t (n x z v)) :
    frobenius A = 3 + chord (rangeAN ((t,x),z)) ^ 2 := by
  have h₀ : diagonal t (n x z (e,0,0)) = (exp t • e,0,0) := by
    change diagonal t (n x z (first e)) = _
    rw [first_fixed]; simp [diagonal,first]
  rw [rangeAN,sourceDistance_sq,flatten_sq]
  have hz : size 0 = 0 := by simp [size]
  have hh : size (skew x e) = size x := by rw [skew,size_mul,size_I,size_e,size_adj,mul_one]
  have he : exp t * exp (-t) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  simp [frobenius,Fin.sum_univ_succ,basis,h,h₀,second_image,image_last,energy,first,
    size_smul,size_e,hz,hh,size_upper,speed]
  linear_combination (-2-size x) * he

variable {G : Type*} [Group G] [TopologicalSpace G] {B K : Subgroup G}
    (A : Matrices B K) (hK : ∀ (k : K) u v, form (A.act k u) (A.act k v) = form u v)

namespace Matrices

theorem left_trace (g : G) (k : K) :
    frobenius (A.act (k*g)) = frobenius (A.act g) := by
  simp only [frobenius,map_mul,mul_apply_eq_comp,A.compact]

include hK

theorem preserves_all (g : G) (u v : Space) : form (A.act g u) (A.act g v) = form u v := by
  conv_lhs => rw [← A.reconstruct g]
  simp only [map_mul,mul_apply_eq_comp,A.preserves,hK]

theorem inverse_trace (g : G) : frobenius (A.act g⁻¹) = frobenius (A.act g) := by
  apply frobenius_inverse
  intro x y
  have h := A.preserves_all hK g (A.act g⁻¹ x) y
  rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one] at h
  exact h.symm

theorem right_trace (g : G) (k : K) :
    frobenius (A.act (g*k)) = frobenius (A.act g) := by
  rw [← A.inverse_trace hK, mul_inv_rev,← Subgroup.coe_inv,A.left_trace,A.inverse_trace hK]

theorem trace_radial (g : G) :
    frobenius (A.act g) = 3 + chord (A.roots.radial g)^2 := by
  conv_lhs => rw [← A.reconstruct g,A.right_trace hK]
  change frobenius (A.act (A.β g)) = 3 + chord (rangeAN (A.decode (A.β g))) ^ 2
  obtain ⟨⟨⟨t,x⟩,z⟩,he⟩ := A.onto (A.β g)
  rw [← he,A.decode_param]
  exact frobenius_an _ _ _ _ (A.matrix _ _ _)

theorem radial_of_kak {g : G} {r : ℝ} {k l : K} (hr : 0 ≤ r)
    (h : g = k * A.frame.a r * l) : A.roots.radial g = r := by
  have he := A.trace_radial hK g
  conv_lhs at he => rw [h,A.right_trace hK,A.left_trace]
  rw [frobenius_diag (A.act (A.frame.a r)) r (A.frame.torus r)] at he
  exact chord_strict.injective ((sq_eq_sq₀ (chord_nonneg.mpr (A.roots.radial_nonneg _))
    (chord_nonneg.mpr hr)).mp (add_left_cancel he.symm))

end Matrices
end BMSZ.Analysis.Principal.Model.Witt
