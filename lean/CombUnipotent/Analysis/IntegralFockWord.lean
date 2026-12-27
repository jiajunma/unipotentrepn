import CombUnipotent.Analysis.IntegralFockBalanced

/-! # A compact commutator presentation of each factor -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Canonical.Action
open Kernel

variable {G : Type*} [Group G] {K : Subgroup G} (j : K)

def word (p : K × G) : G := p.1.val * (p.2 * j.val) * (j.val * p.2)⁻¹

theorem word_one (k : K) : word j (k,1) = k.val := by
  simp only [word,one_mul,mul_one,mul_inv_cancel_right]

theorem word_surjective {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} (π : G →* C.realGroup) (hs : Function.Surjective π)
    (i : compact π) (hi : π i = C.inverter) : Function.Surjective (word i) := by
  intro g
  obtain ⟨k,b,hk,hg,_,hr,hd,_⟩ := C.polar_decomposition (π g)
  obtain ⟨D⟩ := hd 1
  obtain ⟨u,hu⟩ := hs (D.power (1/2))
  let w := (u*i.val)*(i.val*u)⁻¹
  have hw : π w = b 1 := by
    unfold w
    rw [map_mul,map_inv,map_mul,map_mul,hi,hu]
    have h : C.inverter * D.power (1/2) = (D.power (1/2))⁻¹ * C.inverter :=
      mul_inv_eq_iff_eq_mul.mp (D.power_conj (hr 1) _)
    rw [h,mul_inv_rev,inv_inv,← mul_assoc,mul_inv_cancel_right,D.power_square]
  have hm : g*w⁻¹ ∈ compact π := by
    change (π _).val ∈ C.compactGroup
    rw [map_mul,map_inv,hw,hg,mul_inv_cancel_right]
    exact hk
  refine ⟨(⟨g*w⁻¹,hm⟩,u),?_⟩
  change g * w⁻¹ * _ * _ = g
  rw [mul_assoc]
  exact inv_mul_cancel_right g w

variable [TopologicalSpace G] {l : ℕ} (A : Canonical.Action G l)

theorem trivial_left {k : G} (hk : (A.lift k).UnitaryFrame) (g : G) : A.phase k g = 1 := by
  apply A.phase_unique (k*g)
  intro v
  rw [← A.phase_spec,Circle.coe_one,one_smul]
  exact ((A.lift g).trans (A.lift k)).unique_pos _ (fun x ↦ (A.sym_mul _ _ x).symm)
    ((A.lift g).pos_right _ (A.pos _) (A.fixed _ hk)) (A.pos _) v

theorem trivial_right {k : G} (hk : (A.lift k).UnitaryFrame) (g : G) : A.phase g k = 1 := by
  apply A.phase_unique (g*k)
  intro v
  rw [← A.phase_spec,Circle.coe_one,one_smul]
  exact ((A.lift k).trans (A.lift g)).unique_pos _ (fun x ↦ (A.sym_mul _ _ x).symm)
    ((A.lift g).pos_left _ (A.pos _) (A.fixed _ hk)) (A.pos _) v

theorem split_word (hk : ∀ g ∈ K, (A.lift g).UnitaryFrame) (u : A.Split) (p : K × G) :
    u.z (word j p) = u.z p.1 / A.phase (word j p) (j.val*p.2) := by
  have h := congrArg u.z (show word j p * (j.val*p.2) = p.1.val*(p.2*j.val)
    from inv_mul_cancel_right _ _)
  rw [u.mul,u.mul,u.mul,u.mul,A.trivial_left (hk _ p.1.property),
    A.trivial_right (hk _ j.property),A.trivial_left (hk _ j.property)] at h
  rw [div_eq_mul_inv,eq_mul_inv_iff_mul_eq]
  refine mul_right_cancel (b := u.z p.2 * u.z j.val) ?_
  simpa only [one_mul,mul_one,mul_assoc,mul_left_comm,mul_comm] using h

end BMSZ.Analysis.Heisenberg.Canonical.Action
