import CombUnipotent.Analysis.IntegralLeviScalePath

/-! # Agreement on the general linear factors and reduction to reflections -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal Graded BMSZ.Orbit.MYD _root_.ILS
open scoped Classical
universe u
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {x : Module.End ℂ V}
  {η : G →* ℂ} {E F : ILS} {b : Kind} {χ : G → ℂ}
  {A B : isotropy C x →* ℂ} {g : V ≃ₗ[ℂ] V}

variable {l : ℕ} {R : StringFamily C l} (H : Frame R)
  {i : Fin l} {v w : (R.M i).V}
  (hd : (R.M i).space.d = -1) (hv : (R.M i).space.S v = v)
  (hw : (R.M i).space.S w = -w) (he : (R.M i).space.B w v = 1)
open Graded.Levi

omit [FiniteDimensional ℂ V] in
include hd in
theorem paired_agree (e f : Datum s H.X) :
    e.twist.comp (H.factor i) = f.twist.comp (H.factor i) := by
  let D := (R.M i).space
  by_cases hv : ∃ v, D.S v = v ∧ v ≠ 0
  · obtain ⟨v,hv,hne⟩ := hv
    obtain ⟨w,hw,hn⟩ := pick_dual (hv.trans (one_smul ℂ v).symm) (.inl rfl) hne
    have hD : D.d = -1 := hd
    rw [hD,mul_one,neg_one_smul] at hw
    have hn' : D.B w v ≠ 0 := by
      intro h
      exact hn (by rw [D.B_swap w v,h,mul_zero])
    let u := (D.B w v)⁻¹ • w
    have hu : D.S u = -u := by unfold u;rw [map_smul,hw,smul_neg]
    have he : D.B u v = 1 := by unfold u;rw [BilinForm.smul_left,inv_mul_cancel₀ hn']
    obtain ⟨j,hj⟩ := general_linear hd (H.factor_algebraic e.polynomial i)
    obtain ⟨k,hk⟩ := general_linear hd (H.factor_algebraic f.polynomial i)
    have ht (d : Datum s H.X) {m : ℤ} (hm : d.twist.comp (H.factor i) = powerDet D 1 m)
        (z : ℂˣ) : d.twist (H.factor i (scalePair hd hv hu he z)) = z.val ^ m := by
      rw [← MonoidHom.comp_apply,hm]
      change gradeDet D _ 1 ^ m = _
      rw [scalePair,pair_det,he,mul_one,add_sub_cancel]
    rw [hj,hk,scale_agree H hd hv hu he e f (ht e hj) (ht f hk)]
  push Not at hv
  apply MonoidHom.ext
  intro p
  have hh := fixed_plus hd p (fun v hg ↦ by rw [hv v hg,map_zero])
  rw [hh,map_one,map_one]

variable {μ ν : C.complexK →* ℂ}

theorem orthogonal_agree (hd : C.d = 1) (hε : C.ε = 1) (hm : AlgebraicOn μ)
    (hn : AlgebraicOn ν)
    (he : ∀ (a : ℂ), a = 1 ∨ a = -1 → ∀ (v : V) (hg : C.S v = a • v)
      (hv : C.B v v ≠ 0), μ (reflect hd hε hg hv) = ν (reflect hd hε hg hv)) : μ = ν := by
  apply increase fixed
  intro p
  by_cases h : ∀ v : V, ∀ a : ℂ, a = 1 ∨ a = -1 → C.S v = a • v →
      C.B (p.val v - v) (p.val v - v) = 0
  · have hi := radical hd hε p h
    have hu : (p.val.toLinearMap - 1)^2 = 0 := by
      rw [pow_two]
      apply LinearMap.ext
      intro x
      change p.val (p.val x - x) - (p.val x - x) = 0
      exact sub_eq_zero.mpr (hi x)
    exact Or.inl ((hm.trivial ⟨2,hu⟩).trans (hn.trivial ⟨2,hu⟩).symm)
  push Not at h
  obtain ⟨x,a,ha,hx,hz⟩ := h
  let q := reflect hd hε (diff_grade hx p) hz
  refine Or.inr ⟨q,he a ha _ _ hz,lt_of_le_of_ne ?_ ?_⟩
  · intro y hy
    rw [mem_fixed]
    change q.val (p.val y) = y
    rw [mem_fixed.mp hy,reflect_apply,dual_fixed p x y hy,mul_zero,zero_smul,add_zero]
  intro hf
  have hi : x ∈ fixed (q*p) := mem_fixed.mpr
    (move hd hε (diff_grade hx p) (isometry p x x) hz)
  have h' := mem_fixed.mp (show x ∈ fixed p by rwa [hf])
  exact hz (by rw [h',sub_self,map_zero])

end BMSZ.Analysis.SectionTen.Moment.Cycle
