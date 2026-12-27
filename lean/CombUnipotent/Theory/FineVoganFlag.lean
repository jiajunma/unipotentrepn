import CombUnipotent.Theory.FineVoganIndex
import CombUnipotent.Theory.FineStage

/-! # The split character in the nested geometric models -/

noncomputable section

namespace BMSZ.Theory.FineVogan
open Analysis (Kind)
open Counting Counting.BlockSigns
open scoped Classical
open SplitVogan
open CharacterSpace

open Orbit
open GoodUnitary (Slots)
open FineMatrix (Model Frame)
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {C : ClassicalSpace V} {xs : DualPart} {s : Kind} {D : Model C G}
    {h : DualOrbit xs (root s)} {a : Bad.PAP (badDiagram h) s}
    {F : Frame C (nb xs s)} {e : Fin (nb xs s) ≃ Slots (bad xs s)}

open FineRefine (factors inclusion minimal)

/-- The Cartan coordinates of the refined parabolic use the numbering
which puts the trivial coordinates first. -/
def ordered (D : Model C G) (F : Frame C (nb xs s))
    (e : Fin (nb xs s) ≃ Slots (bad xs s)) (h : DualOrbit xs (root s))
    (a : Bad.PAP (badDiagram h) s) : minimal D F e →* Torus (nb xs s) :=
  (coordinates (numbering h a)).comp (factors D F e)

theorem inflated (h : DualOrbit xs (root s)) (a : Bad.PAP (badDiagram h) s) :
    (character (splitParam h a)).comp (coordinates (numbering h a)) =
      GLPrincipal.splitCharacter h a :=
  product (numbering h a) (splitParam h a)

theorem refined (D : Model C G) (F : Frame C (nb xs s))
    (e : Fin (nb xs s) ≃ Slots (bad xs s)) (h : DualOrbit xs (root s))
    (a : Bad.PAP (badDiagram h) s) (g : minimal D F e) :
    FineRefine.split D h a F e g = character (splitParam h a) (ordered D F e h a g) := by
  rw [FineRefine.split,← inflated]
  rfl

variable [TopologicalSpace G] {χ : D.compact →* ℂ}

theorem genuine (h : DualOrbit xs (root s)) (a : Bad.PAP (badDiagram h) s)
    (u : D.Lift F e χ) (g : minimal D F e) :
    FineRefine.genuineSplit h a u g =
      GLUnitary.chi _ (u.map (inclusion D F e g)) *
        character (splitParam h a) (ordered D F e h a g) := by
  rw [FineRefine.genuineSplit,MonoidHom.mul_apply,refined]
  rfl

/-- The twist is fixed before comparing the two real parameters. -/
theorem cancel (u : D.Lift F e χ) (a a' : Bad.PAP (badDiagram h) s)
    (g : minimal D F e) :
    FineRefine.genuineSplit h a u g = FineRefine.genuineSplit h a' u g ↔
      character (splitParam h a) (ordered D F e h a g) =
        character (splitParam h a') (ordered D F e h a' g) := by
  rw [genuine,genuine,mul_right_inj' (IsUnit.ne_zero (IsUnit.map _
    (Group.isUnit (u.map (inclusion D F e g)))))]

end BMSZ.Theory.FineVogan
