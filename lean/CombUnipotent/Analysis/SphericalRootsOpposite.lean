import CombUnipotent.Analysis.SphericalRootsFlag

/-! # The opposite nilradical and the compact centralizer -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real MeasureTheory Filter Topology

variable {R : Signature} {n z : ℕ} {o : Order R n}
  {G : Type*} [Group G] [TopologicalSpace G] {B K M L : Subgroup G}
  {C : Triangular.Chart B (w o)}

def opposite (C : Triangular.Chart B (w o)) (u : G) (x : Coord n) : G :=
  u * (C.split (0,x) : G) * u⁻¹

/-- A representative of the longest Weyl element, and product coordinates
on the opposite nilradical extended by its compact centralizer. -/
structure Opposite {o : Order R n} (C : Triangular.Chart B (w o)) (K M L : Subgroup G) where
  longest : K
  reverse : ∃ v, (∀ i, 0 < w o v i) ∧
    ∀ s : ℝ, ray C s * (longest : G) = longest * (axis C (s • v))⁻¹
  compact : M ≤ K
  central : ∀ (m : M) (s : ℝ), ray C s * m = (m : G) * ray C s
  split : (M × Coord n) ≃ₜ L
  read : ∀ m x, (split (m,x) : G) = m * (opposite C longest x)⁻¹
  quotient : ∀ l p, (split.symm (l*p)).1 = (split.symm l).1 * (split.symm p).1

namespace Opposite
variable (O : Opposite C K M L)

def element (x : Coord n) := opposite C O.longest x

theorem zero : O.element 0 = 1 := by
  rw [element,opposite,C.one,Subgroup.coe_one,mul_one,mul_inv_cancel]

theorem right (x y : Coord n) :
    O.element x * O.element y = O.element (C.split.symm (C.split (0,x) * C.split (0,y))).2 := by
  have he : C.split (0,(C.split.symm (C.split (0,x) * C.split (0,y))).2) =
      C.split (0,x) * C.split (0,y) := by
    have h := C.split.apply_symm_apply (C.split (0,x) * C.split (0,y))
    have ha : (C.split.symm (C.split (0,x) * C.split (0,y))).1 = 0 := by
      rw [C.add,C.split.symm_apply_apply,C.split.symm_apply_apply,zero_add]
    conv_rhs => rw [← h]
    exact congrArg C.split (Prod.ext ha.symm rfl)
  simp only [element,opposite,he,Subgroup.coe_mul,mul_assoc,inv_mul_cancel_left]

variable [IsTopologicalGroup G]

theorem translate (l : L) (m : M) : ∃ f : Coord n → Coord n, MeasurePreserving f ∧
    ∀ x, l * O.split (m,x) = O.split ((O.split.symm l).1*m,f x) := by
  let p := l * O.split (m,0)
  let y := (O.split.symm p).2
  let f := fun x : Coord n ↦ (C.split.symm (C.split (0,x) * C.split (0,y))).2
  have ha : (O.split.symm p).1 = (O.split.symm l).1 * m := by
    rw [show p = _ from rfl,O.quotient,O.split.symm_apply_apply]
  have h : (l : G) * m = ((O.split.symm l).1*m : M) * (O.element y)⁻¹ := by
    have he : O.split ((O.split.symm l).1*m,y) = p := by
      rw [← ha,show y = _ from rfl,Prod.mk.eta,O.split.apply_symm_apply]
    have hh := congrArg Subtype.val he
    change (O.split (_,y) : G) = ((l * O.split (m,0) : L) : G) at hh
    rw [Subgroup.coe_mul,O.read,O.read,← element,← element,O.zero,inv_one,mul_one] at hh
    exact hh.symm
  refine ⟨f,?_,?_⟩
  · apply (C.right (C.split (0,y)) 0).volume
    exact (C.split.symm.continuous.comp
      ((C.split.continuous.comp (continuous_const.prodMk continuous_id')).mul
        continuous_const)).snd.measurable
  · intro x
    apply Subtype.ext
    rw [Subgroup.coe_mul,O.read,O.read,← element,← element,← mul_assoc,h,
      show O.element (f x) = _ from (O.right x y).symm,mul_inv_rev,mul_assoc]

theorem contracts (x : Coord n) :
    Tendsto (fun s ↦ ray C s * O.element x * (ray C s)⁻¹) atTop (𝓝 1) := by
  obtain ⟨v,hv,he⟩ := O.reverse
  have hh : Tendsto (fun s : ℝ ↦ dilate (w o (s • v)) x) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    have h := tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.atTop_mul_const (hv i) tendsto_id)
    simpa only [Function.comp_def,id,dilate,w_smul,zero_mul,Pi.zero_apply] using h.mul_const (x i)
  have hm (s : ℝ) : ray C s * O.element x * (ray C s)⁻¹ =
      O.element (dilate (w o (s • v)) x) := by
    have h₁ := congrArg Inv.inv (he s)
    rw [mul_inv_rev,mul_inv_rev,inv_inv] at h₁
    have h₂ : (axis C (s • v))⁻¹ * (C.split (0,x) : G) * axis C (s • v) =
        (C.split (0,dilate (w o (s • v)) x) : G) := congrArg Subtype.val (C.conjugate _ _ _)
    simp only [element,opposite]
    rw [← mul_assoc,← mul_assoc,he,mul_assoc _ (O.longest : G)⁻¹,h₁,← h₂]
    simp only [mul_assoc]
  have hc : Continuous O.element :=
    (continuous_const.mul (continuous_subtypeVal.comp
      (C.split.continuous.comp (continuous_const.prodMk continuous_id')))).mul continuous_const
  simp only [hm]
  simpa only [Function.comp_def,O.zero] using (hc.tendsto _).comp hh

include O in
theorem limit (l : L) : ∃ k : K, Tendsto
    (fun s ↦ ray C s * (l : G)⁻¹ * (ray C s)⁻¹) atTop (𝓝 (k : G)) := by
  obtain ⟨⟨m,x⟩,rfl⟩ := O.split.surjective l
  refine ⟨⟨(m : G)⁻¹,K.inv_mem (O.compact m.property)⟩,?_⟩
  have hm (s : ℝ) : ray C s * (O.split (m,x) : G)⁻¹ * (ray C s)⁻¹ =
      ray C s * O.element x * (ray C s)⁻¹ * (m : G)⁻¹ := by
    have h := congrArg Inv.inv (O.central m s)
    rw [mul_inv_rev,mul_inv_rev] at h
    rw [O.read,← element,mul_inv_rev,inv_inv,← mul_assoc,mul_assoc _ (m : G)⁻¹,h]
    simp only [mul_assoc]
  simp only [hm]
  simpa only [one_mul] using (O.contracts x).mul_const (m : G)⁻¹

end Opposite
end BMSZ.Analysis.Positive.ClassicalRoots
