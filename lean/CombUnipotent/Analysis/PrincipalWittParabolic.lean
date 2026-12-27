import CombUnipotent.Analysis.PrincipalWittLevi

/-! # The full line stabilizer and the inducing character -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt.Three
open Real
open QMat (zero_mul mul_zero e_mul adj_e adj_zero)

theorem adjust (p : RootSpace) (x : Space) (hx : x.2.2 = 0) :
    ∃ q, param p x = first q + x := by
  refine ⟨(param p x).1 - x.1,?_⟩
  apply Prod.ext
  · simp [first]
  · apply Prod.ext <;> simp [matrix,n,diagonal,first,hx,mul_zero]

theorem conjugate_upper (m : M) (p : RootSpace) :
    m.val.val * param p * m.val.val⁻¹ ∈ B := by
  let k := m.val.val
  obtain ⟨a,ha⟩ := line m
  obtain ⟨q,hq⟩ : ∃ q, k⁻¹ u = first q := line (m⁻¹)
  apply upper _ p.1.1
  · change (k * param p * k⁻¹) u = _
    rw [datum.mul_apply,datum.mul_apply,hq,param_first,datum.smul_apply,← hq,datum.apply_inv]
  · have hn : (k⁻¹ second).2.2 = 0 := by
      rw [← form_u,← preserves k u (k⁻¹ second),datum.apply_inv]
      change form (m.val.val u) _ = _
      rw [ha]
      simp [form,second,first,skew,mul_zero,adj_zero,zero_mul]
    obtain ⟨b,hb⟩ := adjust p (k⁻¹ second) hn
    change ((k * param p * k⁻¹) second).2.1 = _
    rw [datum.mul_apply,datum.mul_apply,hb,datum.add_apply,datum.apply_inv,
      first_image (g := k) ha]
    simp [first,second]

theorem levi : frame.Levi M where
  normalizes m b := by
    obtain ⟨_,⟨p,rfl⟩⟩ := b
    refine ⟨⟨_,conjugate_upper m p⟩,?_⟩
    exact (inv_mul_cancel_right (m.val.val * param p) m.val.val).symm
  stabilizes m := line m

theorem stabilizer (g : G) :
    (∃ q, g u = first q) ↔ ∃ (b : B) (m : M), g = b.val * m.val.val := by
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨b,k,h⟩ := factor g
    have hk : k ∈ M := by
      obtain ⟨p,hp⟩ := B.inv_mem b.property
      refine ⟨exp p.1.1 • q,?_⟩
      have he : k.val = param p * g := by rw [hp,h,inv_mul_cancel_left]
      rw [he,datum.mul_apply,hq,param_first]
      simp [first]
    exact ⟨b,⟨k,hk⟩,h⟩
  · rintro ⟨⟨_,⟨p,rfl⟩⟩,m,rfl⟩
    obtain ⟨q,hq⟩ := line m
    refine ⟨exp p.1.1 • q,?_⟩
    change (param p * m.val.val) u = _
    rw [datum.mul_apply,hq,param_first]
    simp [first]

end BMSZ.Analysis.Principal.Model.Witt.Three
