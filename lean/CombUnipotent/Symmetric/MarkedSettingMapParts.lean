import CombUnipotent.Annihilator.HarishChandra
import Mathlib.Tactic.Abel

/-! # Complex coordinates of a real Lie map -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV
open scoped LieGroup Manifold ContDiff

theorem form_coordinates_bijective {A : SmoothGroup} {D : LieData} (j : LieData.RealMap A D)
    (hj : Function.Injective j.map) (h : D.RealForm (Set.range j.map)) :
    Function.Bijective (fun p : A.lie × A.lie ↦ j.map p.1 + Complex.I • j.map p.2) := by
  constructor
  · rintro ⟨X, Y⟩ ⟨U, V⟩ hpq
    let t : A.lie → Set.range j.map := fun Z => ⟨j.map Z, Z, rfl⟩
    have hpair := h.1 (a₁ := (t X, t Y)) (a₂ := (t U, t V)) hpq
    obtain ⟨h1, h2⟩ := Prod.mk.inj hpair
    have e1 : j.map X = j.map U := congrArg Subtype.val h1
    have e2 : j.map Y = j.map V := congrArg Subtype.val h2
    rw [hj e1, hj e2]
  · intro Z
    obtain ⟨q, hq⟩ := h.2 Z
    obtain ⟨X, hX⟩ := q.1.2
    obtain ⟨Y, hY⟩ := q.2.2
    refine ⟨(X, Y), ?_⟩
    have hgoal : j.map X + Complex.I • j.map Y = q.1.val + Complex.I • q.2.val := by
      rw [hX, hY]
    exact hgoal.trans hq

theorem form_coordinates_smul {A : SmoothGroup} {D : LieData} (j : LieData.RealMap A D) (z : ℂ)
    (X Y : A.lie) :
    z • (j.map X + Complex.I • j.map Y) = j.map (z.re • X - z.im • Y) + Complex.I • j.map (z.im • X + z.re • Y) := by
  conv_lhs => rw [← Complex.re_add_im z, add_smul]
  simp only [map_add, map_sub, j.scalar, smul_add, smul_smul, mul_assoc, Complex.I_mul_I, mul_neg, mul_one, neg_smul, mul_comm Complex.I]
  abel

theorem form_coordinates_lie {A : SmoothGroup} {D : LieData} (j : LieData.RealMap A D)
    (X Y U V : A.lie) :
    ⁅j.map X + Complex.I • j.map Y, j.map U + Complex.I • j.map V⁆ = j.map (⁅X,U⁆ - ⁅Y,V⁆) + Complex.I • j.map (⁅X,V⁆ + ⁅Y,U⁆) := by
  simp only [map_add, map_sub, j.bracket, add_lie, lie_add, smul_lie, lie_smul, smul_smul, Complex.I_mul_I, neg_one_smul, smul_add]
  abel

theorem setting_scalar_compatibility {A : SmoothGroup} {D : LieData} {F : RealFormData A D}
    (S : RealSetting F) (t : ℝ) (X : A.lie) :
    S.identify.map (S.ι.diff (t • X)) = (t : ℂ) • S.identify.map (S.ι.diff X) := by rw [map_smul, S.identify.scalar]

theorem setting_bracket_compatibility {A : SmoothGroup} {D : LieData} {F : RealFormData A D}
    (S : RealSetting F) (X Y : A.lie) :
    S.identify.map (S.ι.diff ⁅X,Y⁆) = ⁅S.identify.map (S.ι.diff X), S.identify.map (S.ι.diff Y)⁆ := by rw [LieHom.map_lie, S.identify.bracket]

theorem setting_mixed_zero {A : SmoothGroup} {D : LieData} {F : RealFormData A D}
    (S : RealSetting F) (X Y : A.lie) :
    S.identify.map (S.ι.diff X) + Complex.I • S.identify.map (S.ι.diff Y) = 0 ↔ S.ι.diff X = 0 ∧ S.ι.diff Y = 0 := by
  let t : A.lie → Set.range (fun Z ↦ S.identify.map (S.ι.diff Z)) :=
    fun Z ↦ ⟨S.identify.map (S.ι.diff Z), ⟨Z, rfl⟩⟩
  constructor
  · intro h
    have hpair : (t X, t Y) = (t 0, t 0) := by
      apply S.form.1
      change S.identify.map (S.ι.diff X) + Complex.I • S.identify.map (S.ι.diff Y) =
        S.identify.map (S.ι.diff 0) + Complex.I • S.identify.map (S.ι.diff 0)
      rw [h]
      simp
    rcases Prod.mk.inj hpair with ⟨hpX, hpY⟩
    constructor
    · apply S.bijective.1
      have hv := congrArg Subtype.val hpX
      simpa [t] using hv
    · apply S.bijective.1
      have hv := congrArg Subtype.val hpY
      simpa [t] using hv
  · rintro ⟨hx, hy⟩
    simp [hx, hy]

theorem setting_kernel_bracket {A : SmoothGroup} {D : LieData} {F : RealFormData A D}
    (S : RealSetting F) (X Y : A.lie) (hY : S.ι.diff Y = 0) :
    ⁅F.j.map X, F.j.map Y⁆ = 0 := by
  have h : ⁅X, Y⁆ = 0 :=
    (LieModule.mem_maxTrivSubmodule ℝ A.lie A.lie Y).mp (S.central Y hY) X
  rw [← F.j.bracket, h, map_zero]

theorem setting_injective_necessary {A : SmoothGroup} {D : LieData} {F : RealFormData A D}
    (S : RealSetting F) (e : D.L →ₗ⁅ℂ⁆ S.complex.L)
    (he : ∀ X, e (F.j.map X) = S.identify.map (S.ι.diff X)) (hi : Function.Injective e) :
    Function.Injective S.ι.diff := by
  intro X Y hXY
  apply F.inj
  apply hi
  rw [he X, he Y, hXY]

end BMSZ.Counting.Symmetric.Marked.Cartan
