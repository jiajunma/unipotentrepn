import CombUnipotent.Howe.DualTranslation
import CombUnipotent.Howe.DualDetection
import CombUnipotent.Howe.DualSimple
import CombUnipotent.Howe.PartnerQuotient
import CombUnipotent.Howe.DualEquivalence

/-!
# Existence of the smooth contragredient on native real classical covers

The construction begins with a single Casselman--Wallach object,
possibly zero or reducible. The compact action, the derivative
paths and both ambient group actions stay fixed throughout.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.InducedUnitary QuotientDual Duality BMSZ.Howe.Tensor
open Moment.Cycle.Stabilizer.FamilyBounds

variable {A : ClassicalGroup} {d : A.CoverData} {X U : Action A.G} {J : Pairing X.V U.V}

theorem CasselmanWallach.smooth_partner (a : CasselmanWallach d (operators X)) :
    ∃ U : Action A.G, ∃ B : Pairing X.V U.V,
      Contragredient d (operators X) (operators U) B := by
  obtain ⟨C,p,hc,hd,hp⟩ := detecting_form a
  let b := a.toSmoothModerate.conjugate
  obtain ⟨B,hB,h⟩ := orbital_pair a.toSmoothModerate b hc
  exact partner_quotient a (diagonal_moderate b (tests_moderate A)) B hB
    (orbital_separates a.toSmoothModerate hc hd hp h)
    (orbital_adjoint C hB (fun x y f ↦ (h x y f).2))

theorem Contragredient.swapped (a : Contragredient d (operators X) (operators U) J) :
    Contragredient d (operators U) (operators X) J.flip :=
  ⟨a.right,a.left,OpenCell.Compact.flip_paired a.pairing⟩

theorem Contragredient.simple_iff (a : Contragredient d (operators X) (operators U) J) :
    X.Simple ↔ U.Simple :=
  ⟨opposite_simple a.left a.right.toSmoothModerate a.pairing,
   opposite_simple a.right a.left.toSmoothModerate a.swapped.pairing⟩

theorem CasselmanWallach.simple_partner (a : CasselmanWallach d (operators X)) (s : X.Simple) :
    ∃ U : Action A.G, ∃ B : Pairing X.V U.V,
      Contragredient d (operators X) (operators U) B ∧ U.Simple := by
  obtain ⟨V,B,h⟩ := a.smooth_partner
  exact ⟨V,B,h,h.simple_iff.mp s⟩

theorem CasselmanWallach.partner_unique (a : CasselmanWallach d (operators X)) :
    ∃ U : Action A.G, ∃ B : Pairing X.V U.V,
      Contragredient d (operators X) (operators U) B ∧
      ∀ (V : Action A.G) (C : Pairing X.V V.V), Contragredient d (operators X) (operators V) C →
        ∃! i : U.V ≃L[ℂ] V.V, (∀ x u, C x (i u) = B x u) ∧
          U.Intertwines V i.toContinuousLinearMap := by
  obtain ⟨V,B,h⟩ := a.smooth_partner
  exact ⟨V,B,h,fun _ _ k ↦ h.exists_unique k⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
