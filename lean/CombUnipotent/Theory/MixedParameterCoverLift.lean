import CombUnipotent.Theory.MixedParameterPlainLevi

/-! # A lift of the computed matrix blocks to the metaplectic Levi -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Flag
open Module MetaplecticLevi
variable {T : Tower} {C : Charts T} {z w : Signs} {S R : Stage}
  {P : Submodule ℂ S.V} (hp : Isotropic S.space P) {b : DualPart}
  (u : Position C S .M z) (v : Position C R .M w)
  (o : hp.adapted.space.gradingSignature = R.signs) (n : finrank ℂ P = b.sum)
  (c : S.toClassicalGroup.CoverData) (d : R.toClassicalGroup.CoverData)


def metaplectic : stabilizer S P →* LinearLevi R b :=
  matrixLevi hp (u.kind.trans v.kind.symm) o (q := false) (by rw [u.kind];rfl) n

theorem metaplectic_onto : Function.Surjective (metaplectic hp u v o n) :=
  matrix_onto hp (u.kind.trans v.kind.symm) o (q := false) (by rw [u.kind];rfl) n

def sign : parabolic u P := ⟨MetaplecticLevi.residual u c,deck u P c⟩

theorem sign_projects : projected u P (sign (P := P) u c) = 1 :=
  Subtype.ext (projection_deck u c)

theorem flag_kernel (a : parabolic u P) :
    projected u P a = 1 ↔ a = 1 ∨ a = sign (P := P) u c := by
  constructor
  · intro h
    rcases (residual_kernel u c a.val).mp (congrArg Subtype.val h) with ha|ha
    · exact Or.inl (Subtype.ext ha)
    · exact Or.inr (Subtype.ext ha)
  · rintro (rfl|rfl)
    · exact map_one _
    · exact sign_projects u c

/-- The geometric covering theorem only needs to provide a homomorphism
above the computed matrix action, with the correct value on the kernel. -/
structure CoverLift (hp : Isotropic S.space P) (u : Position C S .M z) (v : Position C R .M w)
    (o : hp.adapted.space.gradingSignature = R.signs) (n : finrank ℂ P = b.sum)
    (c : S.toClassicalGroup.CoverData) (d : R.toClassicalGroup.CoverData) where
  map : parabolic u P →* MetaplecticLevi.Levi v d b
  over : ∀ q, forget v d b (map q) = metaplectic hp u v o n (projected u P q)
  kernel : map (sign u c) = epsilon v d b

end Flag

end BMSZ.Theory.MixedParameter
