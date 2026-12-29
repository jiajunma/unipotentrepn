import CombUnipotent.Symmetric.MarkedSettingMapParts
import CombUnipotent.Symmetric.MarkedSettingMapTests

/-! # The complex extension of a map from the real Lie algebra -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open BMSZ.Counting.Continuation.AV

variable {D E : LieData} {A : SmoothGroup} (F : RealFormData A D)

/-- The coordinates are Lie algebra elements of the source group, before applying the
real form inclusion. -/
def sourcePair : A.lie × A.lie ≃ D.L :=
  Equiv.ofBijective _ (form_coordinates_bijective F.j F.inj F.form)

theorem sourcePair_apply (X Y : A.lie) :
    sourcePair F (X, Y) = F.j.map X + Complex.I • F.j.map Y := rfl

variable (j : LieData.RealMap A E)

def extendOnPair (Z : D.L) : E.L :=
  j.map ((sourcePair F).symm Z).1 + Complex.I • j.map ((sourcePair F).symm Z).2

theorem extendOnPair_apply (X Y : A.lie) :
    extendOnPair F j (F.j.map X + Complex.I • F.j.map Y) =
      j.map X + Complex.I • j.map Y := by
  rw [← sourcePair_apply, extendOnPair, Equiv.symm_apply_apply]

theorem extendOnPair_add (Z W : D.L) :
    extendOnPair F j (Z + W) = extendOnPair F j Z + extendOnPair F j W := by
  obtain ⟨⟨X, Y⟩, rfl⟩ := (sourcePair F).surjective Z
  obtain ⟨⟨U, V⟩, rfl⟩ := (sourcePair F).surjective W
  rw [sourcePair_apply, sourcePair_apply, form_coordinates_add, extendOnPair_apply,
    extendOnPair_apply, extendOnPair_apply, form_coordinates_add]

theorem extendOnPair_smul (z : ℂ) (Z : D.L) :
    extendOnPair F j (z • Z) = z • extendOnPair F j Z := by
  obtain ⟨⟨X, Y⟩, rfl⟩ := (sourcePair F).surjective Z
  rw [sourcePair_apply, form_coordinates_smul, extendOnPair_apply, extendOnPair_apply,
    form_coordinates_smul]

theorem extendOnPair_lie (Z W : D.L) :
    extendOnPair F j ⁅Z,W⁆ = ⁅extendOnPair F j Z, extendOnPair F j W⁆ := by
  obtain ⟨⟨X, Y⟩, rfl⟩ := (sourcePair F).surjective Z
  obtain ⟨⟨U, V⟩, rfl⟩ := (sourcePair F).surjective W
  rw [sourcePair_apply, sourcePair_apply, form_coordinates_lie, extendOnPair_apply,
    extendOnPair_apply, extendOnPair_apply, form_coordinates_lie]

def extendRealLieMap : D.L →ₗ⁅ℂ⁆ E.L where
  toFun := extendOnPair F j
  map_add' := extendOnPair_add F j
  map_smul' := extendOnPair_smul F j
  map_lie' := fun {Z W} ↦ extendOnPair_lie F j Z W

theorem extendRealLieMap_apply (X : A.lie) :
    extendRealLieMap F j (F.j.map X) = j.map X := by
  change extendOnPair F j (F.j.map X) = j.map X
  simpa only [map_zero, smul_zero, add_zero] using extendOnPair_apply F j X 0

theorem extendRealLieMap_unique (u : D.L →ₗ⁅ℂ⁆ E.L) (h : ∀ X, u (F.j.map X) = j.map X) :
    u = extendRealLieMap F j := by
  apply DFunLike.ext
  intro Z
  obtain ⟨⟨X, Y⟩, rfl⟩ := (sourcePair F).surjective Z
  rw [sourcePair_apply, map_add, map_add, map_smul, map_smul, h, h,
    extendRealLieMap_apply, extendRealLieMap_apply]

end BMSZ.Counting.Symmetric.Marked.Cartan
