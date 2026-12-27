import CombUnipotent.Analysis.IntegralMarkRow

/-! # Transport of graded determinants along a regular moment map -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {e : Module.End ℂ V}


/-- The part removed from the source. It lives entirely in length one. -/
def removed (C : ClassicalSpace V) (D : ClassicalSpace W) (f : V →ₗ[ℂ] W) (a : ℂ) :=
  D.S.eigenspace a ⊓ ker (C.bilAdjoint D f)

variable {H G : Type*} [Group H] [Group G]
  {s : Cover G D} {t : Cover H C} {i : G} {k : H}

namespace Cover.Matches

variable (m : s.Matches t f i k)
include m

omit [FiniteDimensional ℂ W] in
theorem adjoint (y : W) : C.bilAdjoint D f (s.rep i y) = t.rep k (C.bilAdjoint D f y) := by
  have he := C.bilAdjoint_howeAction D (t.compact k).1 (s.compact i).1 f
  rw [m.fixed] at he
  have hx := LinearMap.congr_fun he (s.rep i y)
  rwa [howeAction_apply,LinearEquiv.symm_apply_apply] at hx

omit [FiniteDimensional ℂ W] in
theorem source_rows : Central D (C.momentRight D f) (s.rep i) :=
  Central.of_conj (s.compact i) m.centralizes

omit [FiniteDimensional ℂ W] in
theorem target_rows : Central C (C.momentLeft D f) (t.rep k) :=
  Central.of_conj (t.compact k) m.target

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem stable_range : Stable (s.rep i) (range f) := by
  rintro _ ⟨x,rfl⟩
  exact ⟨t.rep k x,(m x).symm⟩

omit [FiniteDimensional ℂ W] in
theorem stable_removed (a : ℂ) : Stable (s.rep i) (removed C D f a) := by
  refine (m.source_rows.stable_grade a).inf ?_
  intro y hy
  rw [mem_ker,m.adjoint,mem_ker.mp hy,map_zero]

variable (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
  (hk : ker f = ker (C.momentLeft D f))

include hd hf hk

theorem band_image (n : ℕ) (a : ℂ) :
    detOn (s.rep i) (D.kernelEnd (C.momentRight D f) n a ⊓ range f) =
      band C (C.momentLeft D f) (t.rep k) (n+1) a := by
  apply detOn_congr ((m.source_rows.stable_end n a).inf m.stable_range)
    (m.target_rows.stable_end (n+1) a) (C.kernelEndEquiv D f hd hf hk n a)
  intro x
  exact m.adjoint x.val

theorem band_succ (n : ℕ) (a : ℂ) :
    band D (C.momentRight D f) (s.rep i) (n+1) a =
      band C (C.momentLeft D f) (t.rep k) (n+2) a := by
  have he := m.band_image hd hf hk (n+1) a
  rwa [inf_eq_left.mpr (C.kernelEnd_succ_le_range D f n a)] at he

theorem grade_image (a : ℂ) :
    detOn (s.rep i) (D.S.eigenspace a ⊓ range f) =
      sheet C (C.momentLeft D f) (t.rep k) 1 a := by
  rw [sheet,layer,pow_one]
  have hr : Stable (t.rep k) (C.S.eigenspace a ⊓ range (C.momentLeft D f)) := by
    simpa [layer] using m.target_rows.stable_layer 1 a
  apply detOn_congr ((m.source_rows.stable_grade a).inf m.stable_range)
    hr (C.descentGradeEquiv D f hd hf hk a)
  intro x
  exact m.adjoint x.val

theorem split (a : ℂ) {U : Submodule ℂ W} (hu : Stable (s.rep i) U)
    (hU : U ≤ D.S.eigenspace a) (hR : removed C D f a ≤ U) :
    detOn (s.rep i) U =
      detOn (s.rep i) (U ⊓ range f) * detOn (s.rep i) (removed C D f a) := by
  apply detOn_split hu (hu.inf m.stable_range) (m.stable_removed a) inf_le_left hR
    ((C.isCompl_range_ker_bilAdjoint D f hk).disjoint.mono inf_le_right inf_le_right)
  intro y hy
  obtain ⟨x,hx⟩ := C.exists_range_projection D f hk y
  have ha : f x ∈ D.S.eigenspace a := by
    rw [← C.bilAdjoint_mem_grade_iff D f hd hf hk a (show f x ∈ range f from ⟨x,rfl⟩),hx,
      Module.End.mem_eigenspace_iff,(C.mem_polarization_iff_adjoint D hd f).mp hf,
      Module.End.mem_eigenspace_iff.mp (hU hy),map_smul]
  have hb : y - f x ∈ removed C D f a :=
    ⟨Submodule.sub_mem _ (hU hy) ha,mem_ker.mpr (by rw [map_sub,hx,sub_self])⟩
  have hc : f x ∈ U := by simpa using U.sub_mem hy (hR hb)
  exact ⟨f x,⟨hc,x,rfl⟩,y-f x,hb,add_sub_cancel _ _⟩

theorem grade_shift (a : ℂ) :
    gradeDet D (s.rep i) a = sheet C (C.momentLeft D f) (t.rep k) 1 a *
      detOn (s.rep i) (removed C D f a) := by
  rw [gradeDet,m.split hd hf hk a (m.source_rows.stable_grade a) le_rfl inf_le_left,
    m.grade_image hd hf hk]

theorem band_first (a : ℂ) :
    band D (C.momentRight D f) (s.rep i) 0 a =
      band C (C.momentLeft D f) (t.rep k) 1 a * detOn (s.rep i) (removed C D f a) := by
  rw [← m.band_image hd hf hk 0 a]
  apply m.split hd hf hk a (m.source_rows.stable_end 0 a)
  · rw [D.kernelEnd_zero]; exact inf_le_right
  · rw [D.kernelEnd_zero]
    intro y hy
    exact ⟨mem_ker.mpr (show f (C.bilAdjoint D f y) = 0 by rw [mem_ker.mp hy.2,map_zero]),hy.1⟩

/-- Exact transfer of the primitive determinants. Only the first source row
has a contribution from the kernel of the stabilizer projection. -/
theorem row_shift (n : ℕ) (a : ℂ) :
    row D (C.momentRight D f) (s.rep i) n a =
      row C (C.momentLeft D f) (t.rep k) (n+1) a *
        (if n = 0 then detOn (s.rep i) (removed C D f a) else 1) := by
  rw [row,row,m.band_succ hd hf hk n]
  cases n with
  | zero => rw [m.band_first hd hf hk,ite_eq_left rfl,mul_div_right_comm]
  | succ n => rw [m.band_succ hd hf hk n,ite_eq_right (Nat.succ_ne_zero _),mul_one]

end Cover.Matches

end BMSZ.ClassicalSpace.PolarOrbit
