import CombUnipotent.Analysis.PrincipalWittThreeKAK

/-! # Iwasawa decomposition without an external transitivity hypothesis -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt.Three
open Real
open QMat (zero_mul mul_zero e_mul adj_e adj_zero self_adj)

theorem first_move (g : G) : ∃ (k : K) (t : ℝ), (g*k.val) u = exp t • u := by
  let x := g⁻¹ u
  have hn : x ≠ 0 := fun e ↦ u_ne ((datum.apply_inv g u).symm.trans
    ((congrArg g e).trans (datum.zero_apply g)))
  have h₀ : form x x = 0 := (preserves g⁻¹ u u).trans form_first
  obtain ⟨k,hk⟩ := compact_orbit _ (datum.normalize hn)
    (null_smul x (√(datum.dot x x))⁻¹ h₀)
  refine ⟨k,log (√(datum.dot x x))⁻¹,?_⟩
  rw [datum.mul_apply,hk,datum.smul_apply,exp_log (inv_pos.mpr (sqrt_pos.mpr (datum.pos _ hn)))]
  exact congrArg ((√(datum.dot x x))⁻¹ • ·) (datum.apply_inv g u)

theorem center_unique (a x : Quat) (h : adj a + skew x x = a) :
    upper x a.1.re = a := by
  have he : adj (a + -((2:ℝ)⁻¹ • skew x x)) = a + -((2:ℝ)⁻¹ • skew x x) := by
    rw [adj_add,show ∀ q, adj (-q) = -adj q from fun q ↦ by simp [adj],
      adj_smul,adj_skew,smul_neg,neg_neg]
    rw [eq_sub_iff_add_eq.mpr h]
    module
  have hc := self_adj he
  simp [skew_real] at hc
  rw [upper,hc]
  abel

theorem last_move (v : Space) (he : v.2.2 = e) (hn : form v v = 0) :
    ∃ x z, param ((0,x),z) last = v := by
  rw [form,he,mul_e,adj_e,e_mul,sub_eq_zero] at hn
  refine ⟨v.2.1,v.1.1.re,?_⟩
  rw [matrix,image_last,center_unique _ _ hn]
  simp [← he]

theorem decompose_unipotent (d : G) (hu : d u = u) : ∃ (b : B) (l : K), d = b * (l : G) := by
  have he : (d last).2.2 = e := by
    have h := preserves d u last
    rw [hu,form_u,form_u] at h
    exact h
  have hn : form (d last) (d last) = 0 := by rw [preserves,form_last]; simp [last]
  obtain ⟨x,z,hx⟩ := last_move (d last) he hn
  let b : B := ⟨param ((0,x),z),((0,x),z),rfl⟩
  have hb : b.val u = u := by
    change param ((0,x),z) (first e) = _
    rw [matrix,first_fixed]
    simp [diagonal,first,u]
  have hk : b.val⁻¹ * d ∈ K := by
    apply fixed
    · rw [datum.mul_apply,hu]
      exact (congrArg (fun v ↦ b.val⁻¹ v) hb.symm).trans (datum.inv_apply b.val u)
    · rw [datum.mul_apply,← hx]
      exact datum.inv_apply b.val _
  exact ⟨b,⟨_,hk⟩,(mul_inv_cancel_left b.val d).symm⟩

theorem factor (g : G) : ∃ (b : B) (k : K), g = b * (k : G) := by
  obtain ⟨k,t,he⟩ := first_move g
  have hf : ((axis t)⁻¹ * (g*k.val)) u = u := by
    rw [datum.mul_apply,he,← axis_u,datum.inv_apply]
  obtain ⟨b,l,h⟩ := decompose_unipotent _ hf
  let a : B := ⟨axis t,((t,0),0),rfl⟩
  refine ⟨a*b,l*k⁻¹,?_⟩
  rw [Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc,← mul_assoc b.val,← h]
  change g = axis t * ((axis t)⁻¹ * (g*k.val) * k.val⁻¹)
  group

end BMSZ.Analysis.Principal.Model.Witt.Three
