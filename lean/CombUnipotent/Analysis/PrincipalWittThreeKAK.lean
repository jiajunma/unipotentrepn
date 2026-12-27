import CombUnipotent.Analysis.PrincipalWittFix
import CombUnipotent.Analysis.QuaternionFourNormalize

/-! # Cartan decomposition in quaternionic dimension three -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt.Three
open Real

theorem compact_from_pair (d : G) (r : ℝ)
    (hu : d u = exp r • u) (hv : d last = exp (-r) • last) :
    (axis r)⁻¹ * d ∈ K := by
  apply fixed
  · rw [datum.mul_apply,hu,← axis_u,datum.inv_apply]
  · rw [datum.mul_apply,hv,← axis_last,datum.inv_apply]

theorem kak (g : G) : ∃ (r : ℝ) (k l : K), 0 ≤ r ∧ g = k * axis r * l := by
  obtain ⟨x,r,hr,hx,hv,hc,_⟩ := datum.singular g
  rcases hr.eq_or_lt with h|h
  · exact ⟨0,⟨g,hc h.symm⟩,1,le_rfl,by simp [axis_one]⟩
  have hn : hermitian.h u (datum.J u) = 0 := (h_J u u).trans form_first
  obtain ⟨k,l,h₁,h₂⟩ := hermitian.normalize_pair g u x r h u_unit hn hx hv
  rw [J_u,smul_neg] at h₂
  have h₃ : (k.val*g*l.val) last = exp (-r) • last :=
    neg_injective ((map_neg (k.val*g*l.val).val.1 last).symm.trans h₂)
  let b : K := ⟨_,compact_from_pair _ r h₁ h₃⟩
  refine ⟨r,k⁻¹,b*l⁻¹,hr,?_⟩
  rw [Subgroup.coe_mul,Subgroup.coe_inv,Subgroup.coe_inv]
  change g = k.val⁻¹ * axis r * ((axis r)⁻¹ * (k.val*g*l.val) * l.val⁻¹)
  group

end BMSZ.Analysis.Principal.Model.Witt.Three
