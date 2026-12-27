import CombUnipotent.Analysis.PrincipalWittPlaneHC

/-!
# Transitivity on the normalized null cone and KAK

If the compact group fixes the first null vector, the compact Jacobian
of a nontrivial dilation is constant and distinct from one. Hence one
can find a second null ray. Translations move it to every other ray.
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Plane
open MeasureTheory MeasureTheory.Measure Real Polar

variable {d : ℕ}

theorem norm_smul (a : ℝ) (v : X d) : norm (a • v) = a^2*norm v := by
  simp only [norm,sqLen,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,mul_pow,
    ← Finset.mul_sum]
  ring

theorem trace_smul (a : ℝ) (v : X d) : trace (a • v) = a*trace v := by
  simp [trace,mul_add]

theorem null_first (v : X d) (hv : norm v = 0) (hy : v.2.1 = 0) :
    v = trace v • light := by
  have hz : sqLen v.2.2 = 0 := by simpa [norm,hy] using hv
  have he : v.2.2 = 0 := len_zero (by simp [len,hz])
  apply Prod.ext
  · simp [trace,light,hy]
  · exact Prod.ext (by simp [hy,light]) (by simp [he,light])

theorem null_eq (u v : X d) (hu : norm u = 0) (hv : norm v = 0)
    (hy : v.2.1 ≠ 0) (he : u.2 = v.2) : u = v := by
  unfold norm at hu hv
  rw [he] at hu
  exact Prod.ext (mul_right_cancel₀ hy (by linarith)) he

namespace Data
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {B K : Subgroup G} (D : Data B K d)

theorem ray (g : G) : ∃ k : K, ∃ t : ℝ, D.act g light = t • D.act k light := by
  let q := D.iwasawa.κ g⁻¹
  have h : g = ((q⁻¹ : K) : G) * (↑((D.b g⁻¹)⁻¹) : G) := by
    rw [Subgroup.coe_inv,Subgroup.coe_inv,← mul_inv_rev,← D.beta,D.iwasawa.reconstruct,inv_inv]
  obtain ⟨⟨s,z⟩,he⟩ := D.onto ((D.b g⁻¹)⁻¹)
  refine ⟨q⁻¹,exp (2*s),?_⟩
  rw [h,← he,D.act_mul,D.light_action,map_smul]

theorem transitive {w : K} (hw : (D.act w light).2.1 ≠ 0)
    (v : X d) (hv : norm v = 0) : ∃ k : K, v = trace v • D.act k light := by
  by_cases hy : v.2.1 = 0
  · exact ⟨1,by rw [Subgroup.coe_one,map_one]; exact null_first v hv hy⟩
  let u := D.act w light
  let c := v.2.1 / u.2.1
  let z := v.2.1⁻¹ • (v.2.2 - c • u.2.2)
  let g := (D.param (0,z) : G) * w
  have he : c • D.act g light = v := by
    refine null_eq _ _ ?_ hv hy ?_
    · rw [norm_smul,D.preserve,light_norm,mul_zero]
    · unfold g
      rw [D.act_mul,Prod.smul_snd,D.matrix]
      change c • (exp (-(2*0))*u.2.1,u.2.1 • z+u.2.2) = _
      have h : c*u.2.1 = v.2.1 := div_mul_cancel₀ _ hw
      simp only [mul_zero,neg_zero,exp_zero,one_mul,Prod.smul_mk,smul_eq_mul,smul_add,
        smul_smul,h]
      unfold z
      rw [smul_inv_smul₀ hy,sub_add_cancel]
  obtain ⟨k,t,hk⟩ := D.ray g
  rw [hk,smul_smul] at he
  have hs := congrArg trace he
  rw [trace_smul,D.compact_trace,show trace (light : X d) = 1 by simp [trace,light],mul_one] at hs
  exact ⟨k,by rw [← hs,he]⟩

omit [IsTopologicalGroup G] in
theorem axis (r : ℝ) :
    D.act (D.a r) base = exp (-(2*r)) • (base : X d) +
        (exp (2*r)-exp (-(2*r))) • light := by
  rw [D.a_action]
  simp [base,light]

theorem kak_of_move {w : K} (hw : (D.act w light).2.1 ≠ 0) (g : G) :
    ∃ k l : K, g = k * D.a (D.radial g) * l := by
  let r := D.radial g
  let x := D.act g base
  let y := exp (-(2*r))
  have h : trace x = exp (2*r)+y := by
    have h' := D.trace_radial g
    change trace x = 2+chord r^2 at h'
    rw [h',chord]
    unfold y
    rw [two_mul,neg_add,exp_add,exp_add]
    nlinarith [show exp r*exp (-r) = 1 by rw [← exp_add,add_neg_cancel,exp_zero]]
  let v := x-y • base
  have hv : norm v = 0 := by
    have h₁ : norm x = 1 := (D.preserve g _).trans base_norm
    have h₂ : exp (2*r)*y = 1 := by unfold y; rw [← exp_add,add_neg_cancel,exp_zero]
    simp only [v,base,norm,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
      smul_zero,sub_zero,smul_eq_mul,mul_one]
    unfold trace at h
    unfold norm at h₁
    nlinarith [congrArg (y*·) h]
  obtain ⟨k,hk⟩ := D.transitive hw v hv
  have he : trace v = exp (2*r)-y := by
    simp only [trace,v,base,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,mul_one]
    unfold trace at h
    linarith
  rw [he] at hk
  have hg : D.act (k * D.a r) base = x := by
    rw [D.act_mul,D.axis,map_add,map_smul,map_smul,D.compact]
    change y • base+(exp (2*r)-y) • D.act k light = _
    rw [← hk,add_comm]
    exact sub_add_cancel _ _
  refine ⟨k,⟨(k * D.a r)⁻¹ * g,(D.stabilizer _).mpr ?_⟩, (mul_inv_cancel_left _ _).symm⟩
  rw [D.act_mul]
  change D.act (k * D.a r)⁻¹ x = base
  rw [← hg,D.act_inv]

variable [MeasurableSpace B] [BorelSpace B] [LocallyCompactSpace B]
    [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (dk : Measure K) [dk.IsHaarMeasure] [IsProbabilityMeasure dk]
    (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]

include dk dg in
theorem moves (hd : 0 < d) : ∃ w : K, (D.act w light).2.1 ≠ 0 := by
  by_contra! h
  have h₁ (k : K) : D.act k light = light := by
    have e := null_first _ ((D.preserve k light).trans light_norm) (h k)
    rw [D.compact_trace,show trace (light : X d) = 1 by simp [trace,light],one_smul] at e
    exact e
  have h₂ (k : K) : (D.coord (k * D.a 1)).1 = 1 := by
    have he := D.trace_inverse (k * D.a 1)
    rw [mul_inv_rev,D.act_mul,← Subgroup.coe_inv,h₁,D.trace_inverse,a,D.coord_param,
      exp_injective.eq_iff] at he
    dsimp at he
    unfold a
    linarith
  have h₃ := D.jac dk dg 1
  simp only [h₂,mul_one,integral_const,probReal_univ,one_smul] at h₃
  exact (one_lt_exp_iff.mpr (show (0:ℝ) < 2*d by positivity)).ne h₃.symm

include dk dg in
theorem kak (hd : 0 < d) (g : G) : ∃ k l : K, g = k * D.a (D.radial g) * l := by
  obtain ⟨_,hw⟩ := D.moves dk dg hd
  exact D.kak_of_move hw g

end Data
end BMSZ.Analysis.Principal.Model.Plane
