import CombUnipotent.Analysis.NativeRallisFlagDeterminant

/-! # Compact conjugation of the two actual Siegel parabolics -/

noncomputable section

namespace BMSZ.Theory.SiegelSeed
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup ClassicalGroup.Family Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate

variable {R : ClassicalGroup}

open Analysis.OpenCell.Induction Cutoff Diagonal.Forms
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U B V : ClassicalGroup} {s : Kind} {xs ys : DualPart} {q r : Orbit.Signs}
  {F : Family A U R s xs q} {G : Family B V R s ys r}
  {i : Cases s xs} {j : Cases s ys}
  {u : F.Coordinates i} {v : G.Coordinates j}

/-- A change of plane between possibly different splittings of the same group. -/
structure Move (u : F.Coordinates i) (v : G.Coordinates j) where
  k : R.native.K
  plane : (nativeFrame u.frame.native).X.map (rep R k.val).val.toLinearMap =
    (nativeFrame v.frame.native).X

namespace Move

theorem exists_move (u : F.Coordinates i) (v : G.Coordinates j) : Nonempty (Move u v) := by
  obtain ⟨k,h,_⟩ := compact_conjugate (nativeFrame u.frame.native).maximal
    (nativeFrame v.frame.native).maximal
  exact ⟨⟨k,h⟩⟩

variable (m : Move u v)

theorem mem {a b : R.G} (e : m.k.val * a = b * m.k.val) :
    a ∈ u.frame.native.large ↔ b ∈ v.frame.native.large := by
  rw [u.frame.native.parabolic,v.frame.native.parabolic]
  exact keeps_change m.plane e

def change : u.frame.native.large ≃* v.frame.native.large where
  toFun a := ⟨m.k.val * a.val * m.k.val⁻¹,(m.mem (by group)).mp a.prop⟩
  invFun b := ⟨m.k.val⁻¹ * b.val * m.k.val,(m.mem (by group)).mpr b.prop⟩
  left_inv a := by apply Subtype.ext; dsimp; group
  right_inv a := by apply Subtype.ext; dsimp; group
  map_mul' a b := by apply Subtype.ext; dsimp; group

theorem law (a : u.frame.native.large) : m.k.val * a.val = (m.change a).val * m.k.val :=
  (inv_mul_cancel_right _ _).symm

theorem continuous : Continuous m.change := by
  exact ((continuous_const.mul continuous_subtypeVal).mul continuous_const).subtype_mk _

theorem determinant (a : u.frame.native.large) :
    SiegelCharacter.determinant u.frame.native a =
      SiegelCharacter.determinant v.frame.native (m.change a) := by
  rw [← SiegelDistribution.block_det,← SiegelDistribution.block_det]
  exact determinant_change m.plane (m.law a) _ _

end Move

end BMSZ.Theory.SiegelSeed
