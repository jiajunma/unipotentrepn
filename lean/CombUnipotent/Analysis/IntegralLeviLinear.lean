import CombUnipotent.Analysis.IntegralLeviAlternate

/-! # Triviality on paired general linear factors -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal Graded BMSZ.Orbit.MYD _root_.ILS
open scoped Classical Topology
open Filter
universe u
variable {G V W Y : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {x : Module.End ℂ V}
  {Ω : Set ℂ} {f g : ℂ → ℂ} {a b : ℂ} {ι : Type*}

open Graded.Levi
variable {l : ℕ} {D : StringFamily C l} (H : Frame D)
  {U : Type*} [Group U] {χ : C.complexK →* U}
  {v w z y : V} {g : V ≃ₗ[ℂ] V} {p q : C.complexK}

namespace CayleyTrivial
variable (hd : C.d = -1) (hv : C.S v = v) (hw : C.S w = -w) (he : C.B w v = 1)

theorem scale_open (t : ℂˣ) (ht : t.val ≠ -1) :
    NoMinus (scalePair hd hv hw he t).val := by
  intro x hx
  have h₁ := congrArg (C.B w) hx
  have h₂ := congrArg (fun u ↦ C.B u v) hx
  simp only [scale_apply,BilinForm.add_left,BilinForm.add_right,BilinForm.smul_left,
    BilinForm.smul_right,he,minus_zero hd hw hw,plus_zero hd hv hv,
    BilinForm.neg_left,BilinForm.neg_right,mul_one,mul_zero,add_zero] at h₁ h₂
  have hw' : C.B w x = 0 := by
    apply (mul_eq_zero.mp (show (t.val+1) * C.B w x = 0 from by linear_combination h₁)).resolve_left
    exact mt eq_neg_of_add_eq_zero_left ht
  have hv' : C.B x v = 0 := by
    apply (mul_eq_zero.mp (show (t.val⁻¹+1) * C.B x v = 0 from by linear_combination h₂)).resolve_left
    intro h
    have hi := congrArg Inv.inv (eq_neg_of_add_eq_zero_left h)
    exact ht (by simpa using hi)
  rw [scale_apply,hw',hv',mul_zero,mul_zero,zero_smul,zero_smul,add_zero,add_zero] at hx
  exact NoMinus.one x hx

theorem scale_trivial (h : CayleyTrivial χ) (t : ℂˣ) :
    χ (scalePair hd hv hw he t) = 1 := by
  by_cases ht : t.val = -1
  · let j : ℂˣ := Units.mk0 2 two_ne_zero
    have hj : j.val ≠ -1 := by change (2:ℂ) ≠ -1; norm_num
    have hj' : (j*t).val ≠ -1 := by rw [Units.val_mul,ht];change (2:ℂ) * -1 ≠ -1;norm_num
    have eq := h _ (scale_open hd hv hw he (j*t) hj')
    change χ (scaleTorus hd hv hw he (j*t)) = 1 at eq
    rw [map_mul,map_mul,show χ (scaleTorus hd hv hw he j) = 1 from
      h _ (scale_open hd hv hw he j hj),one_mul] at eq
    exact eq
  exact h _ (scale_open hd hv hw he t ht)

theorem change_trivial (h : CayleyTrivial χ) (e : a+b+a*b*C.B w v=0) :
    χ (changePair hd hv hw e) = 1 := by
  by_cases hm : C.B w v = 0
  · exact h _ (NoMinus.unipotent (pair_unipotent hd hv hw e hm))
  obtain ⟨u,hu,h₀,t,_,ht⟩ := pair_normalize hd hv hw hm e
  rw [ht,scale_trivial hd hv hu h₀ h]

include hd in
theorem linear_trivial (h : CayleyTrivial χ) (p) : χ p = 1 := by
  refine by_increase (fun p ↦ C.S.eigenspace 1 ⊓ fixed p) ?_ p
  intro p
  by_cases hp : ∀ v, C.S v = v → p.val v = v
  · left;rw [fixed_plus hd p hp,map_one]
  push Not at hp
  obtain ⟨x,hx,hn⟩ := hp
  obtain ⟨w,hw,hu,hv,hf⟩ := moving_dual (hx.trans (one_smul ℂ x).symm)
    p (.inl rfl) hn
  rw [hd,mul_one,neg_one_smul] at hw
  have hx' : C.S (p.val x) = p.val x := by rw [grade,hx]
  have hdif : C.S (x-p.val x) = x-p.val x := by rw [map_sub,hx,hx']
  let q := changePair hd hdif hw (pair_relation hu hv)
  have he : q.val (p.val x) = x := by
    rw [pair_plus _ _ _ _ hx',inv_mul_cancel₀ hu,one_smul,add_sub_cancel]
  refine Or.inr ⟨q,change_trivial hd hdif hw h _,lt_of_le_of_ne ?_ ?_⟩
  · intro y hy
    have hg := (Module.End.mem_eigenspace_iff.mp hy.1).trans (one_smul _ _)
    refine ⟨hy.1,mem_fixed.mpr ?_⟩
    change q.val (p.val y) = y
    rw [mem_fixed.mp hy.2,pair_plus _ _ _ _ hg,hf _ hy.2,mul_zero,zero_smul,add_zero]
  intro h'
  have hxq : x ∈ C.S.eigenspace 1 ⊓ fixed (q*p) :=
    ⟨Module.End.mem_eigenspace_iff.mpr (hx.trans (one_smul _ _).symm),mem_fixed.mpr he⟩
  rw [← h'] at hxq
  exact hn (mem_fixed.mp hxq.2)

end CayleyTrivial

end BMSZ.Analysis.SectionTen.Moment.Cycle
