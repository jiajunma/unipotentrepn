import CombUnipotent.Analysis.PrincipalWittTriangle

/-! # The compact stabilizer of a Witt pair -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt.Three
open Real
open QMat (zero_mul mul_zero e_mul adj_e adj_zero adj_adj)

def u := first e

theorem u_unit : datum.dot u u = 1 := by rw [dot_self,u,energy_first,size_e]

theorem u_ne : u ≠ 0 := by
  intro h
  have he := u_unit
  rw [h,map_zero] at he
  exact zero_ne_one he

theorem J_u : datum.J u = -last := by
  change complex (first e) = _
  simp [complex,first,last]

theorem form_u (x : Space) : form u x = x.2.2 := by
  simp [form,u,first,skew,adj_e,adj_zero,e_mul,zero_mul]

theorem form_last (x : Space) : form last x = -x.1 := by
  simp [form,last,skew,adj_e,adj_zero,e_mul,zero_mul]

theorem form_second : form second second = skew e e := by
  simp [second,form,adj_zero,mul_zero]

theorem decompose (x : Space) :
    datum.R x.1 u + datum.R x.2.1 second + datum.R x.2.2 last = x := by
  change right x.1 u + right x.2.1 second + right x.2.2 last = x
  simp [right,u,first,second,last,e_mul,zero_mul]

theorem apply_columns (g : G) (x : Space) :
    g x = datum.R x.1 (g u) + datum.R x.2.1 (g second) + datum.R x.2.2 (g last) := by
  conv_lhs => rw [← decompose x]
  rw [datum.add_apply,datum.add_apply,datum.comm,datum.comm,datum.comm]

theorem fixed (g : G) (h : g u = u) (h' : g last = last) : g ∈ K := by
  have ht : (g second).2.2 = 0 := by
    have h₁ := preserves g u second
    rw [h,form_u,form_u] at h₁
    exact h₁
  have hs : (g second).1 = 0 := by
    have h₂ := preserves g last second
    rw [h',form_last,form_last,neg_inj] at h₂
    exact h₂
  have hq : size (g second).2.1 = 1 := by
    have he := preserves g second second
    rw [form_second,form,hs,ht,adj_zero,zero_mul,zero_add,sub_zero] at he
    have hh := congrArg size he
    rw [size_skew,size_skew,size_e] at hh
    exact (sq_eq_sq₀ (size_nonneg _) zero_le_one).mp hh
  apply datum.compact_of_le
  intro x
  have hx : g x = (x.1,mul (g second).2.1 x.2.1,x.2.2) := by
    rw [apply_columns,h,h']
    change right x.1 u + right x.2.1 (g second) + right x.2.2 last = _
    simp [right,u,first,last,e_mul,zero_mul,hs,ht]
  rw [dot_self,dot_self,hx]
  simp [energy,size_mul,hq]

theorem axis_u (t : ℝ) : axis t u = exp t • u := by
  rw [axis_apply]
  simp [diagonal,u,first]

theorem axis_last (t : ℝ) : axis t last = exp (-t) • last := by
  rw [axis_apply]
  simp [diagonal,last]

theorem h_J (x y : Space) : hermitian.h x (datum.J y) = form x y := form_eq _ _

theorem compact_orbit (x : Space) (hx : datum.dot x x = 1) (hf : form x x = 0) :
    ∃ k : K, k.val u = x := by
  apply hermitian.transitive u x u_unit hx
  · rw [h_J]
    exact form_first
  · rw [h_J,hf]

theorem null_smul (x : Space) (t : ℝ) (h : form x x = 0) : form (t • x) (t • x) = 0 := by
  rw [← h_J,map_smul,hermitian.smul,hermitian.flip,hermitian.smul,
    adj_smul,← hermitian.flip,h_J,h,smul_zero,smul_zero]

theorem compact_inverse_J (k : K) (x : Space) :
    k.val⁻¹ (datum.J x) = datum.J (k.val⁻¹ x) := datum.compact_J k⁻¹ x

end BMSZ.Analysis.Principal.Model.Witt.Three
