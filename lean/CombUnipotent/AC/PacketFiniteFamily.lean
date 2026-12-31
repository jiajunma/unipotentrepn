import CombUnipotent.AC.PacketObjects

noncomputable section
namespace BMSZ.AC.PacketDescent
open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open Construction DualPart
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable {I : TwoSidedIdeal (UniversalEnvelopingAlgebra ℂ (matrixLie Q))}
  {χ : G → ℂ}
variable {L : Type} [Finite L] {f : L → Pair s}

/-- A bound on finite lists applies to any finite index type. -/
theorem finite_family_bound {n : ℕ} (h : ListBound I χ s n) (hm : ∀ i, Member I χ (f i)) (hf : ∀ i j, Same (f i) (f j) → i = j) : Nat.card L ≤ n := by
  classical
  letI := Fintype.ofFinite L
  have hb := h (Fintype.card L)
    (fun i => f ((Fintype.equivFin L).symm i))
    (fun i => hm _)
    (by
      intro i j hij
      exact (Fintype.equivFin L).symm.injective (hf _ _ hij))
  simpa only [Nat.card_eq_fintype_card] using hb

end BMSZ.AC.PacketDescent
