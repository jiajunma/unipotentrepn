import CombUnipotent.Analysis.IntegralFockHalfGram

/-! # Descent of a compact character through the polar presentation -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Canonical.Action
open Kernel

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G]
  {π : G →* C.realGroup} [Finite π.ker] {j : compact π}
  (χ : G → ℂ)
  (hm : ∀ a ∈ compact π, ∀ b ∈ compact π, χ (a*b) = χ a * χ b)
  (hd : ∀ g : G, ∃ p : ℝ → G, Continuous p ∧ p 1 = g ∧ p 0 ∈ compact π)

include hm hd in
theorem conj_kernel (g : G) (z : G) (hz : π z = 1) : χ (g*z*g⁻¹) = χ z := by
  obtain ⟨p,hc,rfl,hk⟩ := hd g
  let f (t : ℝ) := p t * z * (p t)⁻¹
  have h (t) : f t ∈ π.ker := by
    rw [MonoidHom.mem_ker]; simp only [f,map_mul,map_inv,hz,mul_one,mul_inv_cancel]
  have e : (⟨f 1,h 1⟩ : π.ker) = ⟨f 0,h 0⟩ :=
    (isPreconnected_range (((hc.mul continuous_const).mul hc.inv).subtype_mk h)).subsingleton
      (Set.mem_range_self 1) (Set.mem_range_self 0)
  have hz' : z ∈ compact π := by
    change (π z).val ∈ C.compactGroup
    rw [hz]
    exact C.compactGroup.one_mem
  rw [show p 1*z*(p 1)⁻¹ = p 0*z*(p 0)⁻¹ from congrArg Subtype.val e,
    hm _ ((compact π).mul_mem hk hz') _ ((compact π).inv_mem hk),hm _ hk _ hz',
    mul_right_comm,← hm _ hk _ ((compact π).inv_mem hk),mul_inv_cancel,
    ← hm _ (compact π).one_mem _ hz',one_mul]

include hm hd in
theorem word_character [FiniteDimensional ℂ V] (hj : π j = C.inverter)
    {p q : compact π × G} (h : word j p = word j q) : χ p.1 = χ q.1 := by
  let v := p.2⁻¹ * q.2
  let z := v * j.val * (j.val * v)⁻¹
  have hv : v ∈ compact π := word_transition hj h
  have hc : π j * π v = π v * π j := by
    rw [hj]
    exact Subtype.ext (LinearEquiv.ext hv.2)
  have hz : π z = 1 := by
    rw [show z = v * j.val * (j.val * v)⁻¹ from rfl,map_mul,map_mul π v j.val,map_inv π (j.val*v),map_mul π j.val v,hc,
      mul_inv_cancel]
  have h₀ : χ z = χ 1 := by
    have hu := (compact π).inv_mem ((compact π).mul_mem j.property hv)
    rw [show z = v * j.val * (j.val * v)⁻¹ from rfl,
      hm _ ((compact π).mul_mem hv j.property) _ hu,hm _ hv _ j.property,mul_comm (χ v),
      ← hm _ j.property _ hv,← hm _ ((compact π).mul_mem j.property hv) _ hu,
      mul_inv_cancel]
  have he : p.1.val = q.1.val * (p.2 * z * p.2⁻¹) := by
    have he : q.2 = p.2 * v := (mul_inv_cancel_left p.2 q.2).symm
    apply mul_right_cancel (b := (p.2 * j.val) * (j.val * p.2)⁻¹)
    rw [← mul_assoc p.1.val,show p.1.val * (p.2 * j.val) * _ = word j q from h]
    simp only [word,he,z,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  have hu : p.2 * z * p.2⁻¹ ∈ compact π := by
    change (π _).val ∈ C.compactGroup
    rw [map_mul,map_mul,hz,mul_one,map_inv,mul_inv_cancel]
    exact C.compactGroup.one_mem
  rw [he,hm _ q.1.property _ hu,conj_kernel χ hm hd p.2 z hz,h₀,
    ← hm _ q.1.property _ (compact π).one_mem,mul_one]

end BMSZ.Analysis.Heisenberg.Canonical.Action
