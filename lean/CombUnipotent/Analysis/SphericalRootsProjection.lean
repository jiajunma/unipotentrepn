import CombUnipotent.Analysis.SphericalRootsCross

/-! # A simple root quotient as the limit on its wall -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real Topology Filter

variable {R : Signature} {n : ℕ} (o : Order R n) (P : Simple R)
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {A : Axis G R}

namespace Simple

theorem forward (x : Coord n) :
    Tendsto (fun s : ℝ ↦ dilate (w o (s • P.wall)) x) atTop (𝓝 (P.keep o x)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  by_cases h : w o (P.reflect (height R)) i < 0
  · simp only [keep,dilate,w_smul,P.values o,ite_eq_left h,mul_zero,neg_zero,exp_zero,one_mul]
    exact tendsto_const_nhds
  have ht := tendsto_exp_neg_atTop_nhds_zero.comp
    (Tendsto.atTop_mul_const (P.off o h) tendsto_id)
  simpa only [Function.comp_def,id,dilate,w_smul,zero_mul,keep,ite_eq_right h] using
    ht.mul_const (x i)

theorem backward {x : Coord n} (hx : P.keep o x = 0) :
    Tendsto (fun s : ℝ ↦ dilate (w o (s • P.reflect (height R))) x) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  rcases (P.reflect_ne o i).lt_or_gt with h|h
  · have hz : x i = 0 := by simpa only [keep,ite_eq_left h,Pi.zero_apply] using congrFun hx i
    simp only [dilate,hz,mul_zero,Pi.zero_apply]
    exact tendsto_const_nhds
  have ht := tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.atTop_mul_const h tendsto_id)
  simpa only [Function.comp_def,id,dilate,w_smul,zero_mul,Pi.zero_apply] using ht.mul_const (x i)

variable (A) in
def motion (s : ℝ) (g : G) := (A.a (s • P.wall))⁻¹ * g * A.a (s • P.wall)

variable (A) in
def kernel : Subgroup A.B where
  carrier := {p | (p:G) ∈ A.N ∧ Tendsto (fun s ↦ P.motion A s p) atTop (𝓝 1)}
  one_mem' := by
    refine ⟨A.N.one_mem,?_⟩
    simp only [motion,Subgroup.coe_one,mul_one,inv_mul_cancel]
    exact tendsto_const_nhds
  mul_mem' := by
    intro g h hg hh
    refine ⟨A.N.mul_mem hg.1 hh.1,?_⟩
    simpa only [motion,Subgroup.coe_mul,mul_one,mul_assoc,mul_inv_cancel_left] using hg.2.mul hh.2
  inv_mem' := by
    intro g hg
    refine ⟨A.N.inv_mem hg.1,?_⟩
    simpa only [motion,Subgroup.coe_inv,inv_one,mul_inv_rev,inv_inv,mul_assoc] using hg.2.inv

theorem limit (E : Germ A o) (x : Coord n) :
    Tendsto (fun s ↦ P.motion A s (E.u x)) atTop (𝓝 (E.u (P.keep o x))) := by
  simp only [motion,E.scale]
  exact (E.cont.tendsto _).comp (P.forward o x)

variable [T2Space G] {o}

theorem reflected (E : Germ A o) (u : G)
    (hr : ∀ t, A.a t * u = u * A.a (P.reflect t)) (p : A.B) (hp : p ∈ P.kernel A) :
    u * p * u⁻¹ ∈ A.N := by
  obtain ⟨x,hx⟩ := E.surjective ⟨p,hp.1⟩
  have he : E.u x = (p:G) := congrArg Subtype.val hx
  have hz : P.keep o x = 0 := E.injective ((tendsto_nhds_unique (P.limit o E x)
    (by rw [he]; exact hp.2)).trans E.zero.symm)
  have hw (s : ℝ) :
      A.flow s (u * p * u⁻¹) =
        u * E.u (dilate (w o (s • P.reflect (height R))) x) * u⁻¹ := by
    have h₂ := hr (-(s • height R))
    rw [A.neg,← neg_one_smul ℝ (s • height R),P.reflect_smul,neg_one_smul,A.neg] at h₂
    have h₃ : u⁻¹ * A.a (s • height R) = A.a (P.reflect (s • height R)) * u⁻¹ :=
      inv_mul_eq_iff_eq_mul.mpr (by rw [← mul_assoc,← hr,mul_assoc,mul_inv_cancel,mul_one])
    rw [P.reflect_smul] at h₂ h₃
    rw [Axis.flow,← E.scale,he,← mul_assoc,← mul_assoc,h₂]
    simp only [mul_assoc,h₃]
  change Tendsto (fun s ↦ A.flow s (u * p * u⁻¹)) atTop (𝓝 1)
  simp only [hw]
  simpa only [Function.comp_def,E.zero,mul_one,mul_inv_cancel] using
    (((E.cont.tendsto _).comp (P.backward o hz)).const_mul u).mul_const u⁻¹

end Simple

end BMSZ.Analysis.Positive.ClassicalRoots
