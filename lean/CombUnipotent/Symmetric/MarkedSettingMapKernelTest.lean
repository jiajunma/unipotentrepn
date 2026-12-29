import CombUnipotent.Symmetric.MarkedSettingMapLinear

/-! # The Lie map of the fixed homomorphism and its central kernel -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open BMSZ.Counting.Continuation.AV

variable {D : LieData} {A : SmoothGroup} {F : RealFormData A D} (S : RealSetting F)

def realSettingMap : LieData.RealMap A S.complex where
  map := S.identify.map.comp S.ι.diff.toLinearMap.toAddMonoidHom
  scalar := setting_scalar_compatibility S
  bracket := setting_bracket_compatibility S

def settingLieMap : D.L →ₗ⁅ℂ⁆ S.complex.L :=
  extendRealLieMap F (realSettingMap S)

theorem settingLieMap_apply (X : A.lie) :
    settingLieMap S (F.j.map X) = S.identify.map (S.ι.diff X) :=
  extendRealLieMap_apply F (realSettingMap S) X

theorem settingLieMap_unique (e : D.L →ₗ⁅ℂ⁆ S.complex.L)
    (h : ∀ X, e (F.j.map X) = S.identify.map (S.ι.diff X)) :
    e = settingLieMap S :=
  extendRealLieMap_unique F (realSettingMap S) e h

theorem settingLieMap_mixed (X Y : A.lie) :
    settingLieMap S (F.j.map X + Complex.I • F.j.map Y) =
      S.identify.map (S.ι.diff X) + Complex.I • S.identify.map (S.ι.diff Y) :=
  extendOnPair_apply F (realSettingMap S) X Y

theorem settingLieMap_surjective : Function.Surjective (settingLieMap S) := by
  intro Z
  obtain ⟨⟨X, Y⟩, h⟩ := setting_mixed_surjective S Z
  exact ⟨_, (settingLieMap_mixed S X Y).trans h⟩

theorem settingLieMap_ker (X Y : A.lie) :
    settingLieMap S (F.j.map X + Complex.I • F.j.map Y) = 0 ↔
      S.ι.diff X = 0 ∧ S.ι.diff Y = 0 := by
  rw [settingLieMap_mixed, setting_mixed_zero]

theorem settingLieMap_central {Z : D.L} (h : settingLieMap S Z = 0) :
    Z ∈ LieAlgebra.center ℂ D.L := by
  obtain ⟨⟨X, Y⟩, rfl⟩ := (sourcePair F).surjective Z
  rw [sourcePair_apply, settingLieMap_ker] at h
  rw [sourcePair_apply]
  apply (LieModule.mem_maxTrivSubmodule ℂ D.L D.L _).mpr
  intro W
  obtain ⟨⟨U, V⟩, rfl⟩ := (sourcePair F).surjective W
  rw [sourcePair_apply]
  simp only [add_lie, lie_add, smul_lie, lie_smul, setting_kernel_bracket S _ _ h.1,
    setting_kernel_bracket S _ _ h.2, smul_zero, add_zero]

theorem settingLieMap_bijective :
    Function.Bijective (settingLieMap S) ↔ Function.Injective S.ι.diff := by
  refine ⟨fun h ↦ setting_injective_necessary S _ (settingLieMap_apply S) h.1,
    fun hi ↦ ⟨?_, settingLieMap_surjective S⟩⟩
  intro Z W h
  have he : settingLieMap S (Z - W) = 0 := by rw [map_sub, h, sub_self]
  apply sub_eq_zero.mp
  obtain ⟨⟨X, Y⟩, hXY⟩ := (sourcePair F).surjective (Z - W)
  rw [sourcePair_apply] at hXY
  rw [← hXY, settingLieMap_ker] at he
  have hx : X = 0 := hi (he.1.trans (map_zero _).symm)
  have hy : Y = 0 := hi (he.2.trans (map_zero _).symm)
  rw [← hXY, hx, hy, map_zero, smul_zero, add_zero]

def settingLieEquiv (h : Function.Injective S.ι.diff) : D.L ≃ₗ⁅ℂ⁆ S.complex.L :=
  LieEquiv.ofBijective (settingLieMap S) ((settingLieMap_bijective S).mpr h)

theorem settingLieEquiv_apply (h : Function.Injective S.ι.diff) (X : A.lie) :
    settingLieEquiv S h (F.j.map X) = S.identify.map (S.ι.diff X) :=
  settingLieMap_apply S X

theorem settingLieEquiv_iff :
    (∃ e : D.L ≃ₗ⁅ℂ⁆ S.complex.L, ∀ X, e (F.j.map X) = S.identify.map (S.ι.diff X)) ↔
      Function.Injective S.ι.diff := by
  constructor
  · rintro ⟨e, he⟩
    intro X Y h
    apply F.inj
    apply e.injective
    change e (F.j.map X) = e (F.j.map Y)
    rw [he, he, h]
  · exact fun hi ↦ ⟨settingLieEquiv S hi, settingLieEquiv_apply S hi⟩

end BMSZ.Counting.Symmetric.Marked.Cartan
