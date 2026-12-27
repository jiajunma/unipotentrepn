import CombUnipotent.Orbit.FlagDeterminant
import CombUnipotent.Analysis.IntegralMarkTests

/-! # The character of the general linear stabilizer kernel -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {e : Module.End ℂ V}

open BMSZ.Orbit.SYD BMSZ.Orbit.MYD BMSZ.Orbit.MYD.Theta _root_.ILS
variable {E F R : ILS} {γ : RootType} {n : ℕ} {a : ℂ} {j : ℤ}
variable {H G : Type*} [Group H] [Group G]
  {s : Cover G D} {t : Cover H C} {i : G} {k : H}
variable {η : G →* ℂ} {ν : H →* ℂ} {w z : Signs}
  {χ : G → ℂ} {y : Module.End ℂ W}
variable (r : Reading s (C.momentRight D f) E η χ)
  (v : Vacuum s t γ w z η ν)
  (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
  (hk : ker f = ker (C.momentLeft D f)) (hn : IsNilpotent (C.momentLeft D f))
  (hg : C.d = ordinaryGrade (ordinary γ))

theorem paired_det (hD : D.d = -1) (hi : h ∈ D.complexK) :
    gradeDet D h 1 * gradeDet D h (-1) = 1 := by
  have hp : D.Null (D.S.eigenspace 1) := by
    intro x hx y hy
    have ht := D.B_S x y
    rw [Module.End.mem_eigenspace_iff.mp hx,Module.End.mem_eigenspace_iff.mp hy,one_smul,
      one_smul,hD,neg_one_mul] at ht
    exact (mul_eq_zero.mp (show (2:ℂ) * D.B x y = 0 by
      rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr ht)).resolve_left (by norm_num)
  have hdim : 2 * finrank ℂ (D.S.eigenspace 1) = finrank ℂ W := by
    change 2 * D.gradingSignature.1 = _
    rw [two_mul,← D.gradingSignature_sum,D.gradingSignature_eq_of_d_neg hD]
  have hs (a : ℂ) : Stable h (D.S.eigenspace a) := by
    intro x hx
    rw [Module.End.mem_eigenspace_iff,(D.mem_complexK.mp hi).2,Module.End.mem_eigenspace_iff.mp hx,
      map_smul]
  have hm := hp.det_stabilizer hdim hi.1 (hs 1)
  rw [LinearMap.det_eq_det_restrict_mul_of_isCompl D.grading_isCompl (hs 1) (hs (-1))] at hm
  rw [gradeDet,gradeDet,(hs 1).det,(hs (-1)).det]
  exact hm

include hd hf hk in
theorem deleted_grade (s : Cover G D) (t : Cover H C) (l : s.stabilizer f)
    (a : ℂ) : gradeDet D (s.rep l.val) a = detOn (s.rep l.val) (removed C D f a) := by
  rw [(s.stabilizer_matches t l).grade_shift hd hf hk,map_one,sheet,
    detOn_id (fun _ _ ↦ rfl),one_mul]

include hd hf hk v r in
theorem deleted_character (hD : D.d = -1) (hb : ¬ (γ = .C ∨ γ = .M))
    (l : s.stabilizer f) :
    s.vacuum l.val * χ l.val =
      gradeDet D (s.rep l.val) 1 ^ (bdExponent γ z.1 z.2 + r.power 0 1 - r.power 0 (-1)) := by
  have m := s.stabilizer_matches t l
  have hr := deleted_rows hd hf hk s t l
  have hx : gradeDet D (s.rep l.val) 1 ≠ 0 := (m.source_rows.stable_grade 1).ne
  rw [r.one_row m.source_rows 0 (fun n hn b ↦ by rw [hr,ite_eq_right hn]),
    hr,hr,ite_eq_left rfl,ite_eq_left rfl,← deleted_grade hd hf hk s t l,
    ← deleted_grade hd hf hk s t l,← mul_assoc,v.bd hb,
    ← inv_eq_of_mul_eq_one_right (paired_det hD (s.compact l.val)),inv_zpow,← zpow_neg,
    ← zpow_add₀ hx,← zpow_add₀ hx,← add_assoc,sub_eq_add_neg]

include hd hf hk v r in
theorem survives_bd (hD : D.d = -1) (hb : ¬ (γ = .C ∨ γ = .M))
    (hz : 0 < finrank ℂ (removed C D f 1) →
      bdExponent γ z.1 z.2 + r.power 0 1 - r.power 0 (-1) = 0) :
    Survives s f χ := by
  intro l
  rw [deleted_character r v hd hf hk hD hb]
  by_cases h : 0 < finrank ℂ (removed C D f 1)
  · rw [hz h,zpow_zero]
  have ht : removed C D f 1 = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  rw [deleted_grade hd hf hk s t l,ht,
    detOn_id (fun x hx ↦ by rw [Submodule.mem_bot] at hx; rw [hx,map_zero]),one_zpow]

end BMSZ.ClassicalSpace.PolarOrbit
