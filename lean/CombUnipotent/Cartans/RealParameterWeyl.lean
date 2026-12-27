import CombUnipotent.Cartans.RealParameterCoordinates

/-! # The matrix-table group is exactly the signed stabilizer of the weight coset -/

noncomputable section

namespace BMSZ.Counting.RealTorus.Coherent.Signed
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Orbit Cartans CartanSp
variable {xs : DualPart} {s : Analysis.Kind} {G : Type} [Group G]
  {T : OrbitTable G} {D : G ≃* integralPair xs s} (E : Coordinates T D)

def display : T.ambient →* SignedPerm (Indices xs s) :=
  (block (Equiv.refl _)).comp E.read

theorem display_injective : Function.Injective (display E) :=
  (block_inj _).comp E.inj

def Preserves (w : SignedPerm (Indices xs s)) : Prop :=
  if goodHalf s then CartanB.Langlands.preserves (Equiv.refl _) w
  else CartanD.Langlands.preserves (Equiv.refl _) w

theorem preserves_iff (w : SignedPerm (Indices xs s)) :
    Preserves (xs := xs) (s := s) w ↔
      ∃! u : Cross (AxisB xs s) (AxisG xs s), block (Equiv.refl _) u = w := by
  unfold Preserves
  split
  · exact CartanB.Langlands.full_integral _ _
  · exact CartanD.Langlands.full_integral _ _

theorem allowed_iff (w : Cross (AxisB xs s) (AxisG xs s)) :
    allowed xs s w ↔ (s = .D ∨ s = .Dstar → parity (block (Equiv.refl _) w) = 1) := by
  unfold allowed
  apply forall_congr'
  intro _
  change parity (Roots.blocks w) = 1 ↔ parity (rename (Equiv.refl _) (Roots.blocks w)) = 1
  rw [parity_rename]

theorem full_group (w : SignedPerm (Indices xs s)) :
    (∃! v, display E v = w) ↔
      Preserves (xs := xs) (s := s) w ∧ (s = .D ∨ s = .Dstar → parity w = 1) := by
  rw [preserves_iff]
  constructor
  · rintro ⟨v,rfl,_⟩
    exact ⟨⟨E.read v,rfl,fun y hy ↦ block_inj _ hy⟩,
      (allowed_iff _).mp ((E.range _).mp ⟨v,rfl⟩)⟩
  · rintro ⟨⟨u,rfl,_⟩,hu⟩
    obtain ⟨v,rfl⟩ := (E.range _).mpr ((allowed_iff u).mpr hu)
    exact ⟨v,rfl,fun y hy ↦ display_injective E hy⟩

theorem matrix_group (P : BMSZ.Theory.Packet) (w : SignedPerm (Indices P.xs P.s)) :
    (∃! v, display (coordinates P) v = w) ↔
      Preserves (xs := P.xs) (s := P.s) w ∧ (P.s = .D ∨ P.s = .Dstar → parity w = 1) :=
  full_group _ _

end BMSZ.Counting.RealTorus.Coherent.Signed
