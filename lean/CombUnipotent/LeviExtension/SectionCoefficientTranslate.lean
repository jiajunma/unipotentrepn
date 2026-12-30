import CombUnipotent.LeviExtension.SectionExtendedIntertwine
import CombUnipotent.LeviExtension.SectionTranslateEntry
import CombUnipotent.LeviExtension.CovariantTranslate
import CombUnipotent.LeviExtension.SectionCoefficientAction
import CombUnipotent.LeviExtension.EffectiveWitt

/-! # Coefficient endomorphisms intertwine with translation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment

variable {V G S U Ω : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    [FiniteDimensional ℂ V] [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup U] [Module ℂ U] [Module S U] [IsScalarTower ℂ S U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Coefficient endomorphisms intertwine with translation. -/
theorem section_coefficient_translate
    (hs : ClassicalCover s) (hl : H ≤ levi s E)
    (D : H → End ℂ U) (u : G → S ⊗[ℂ] End ℂ V) (c d : S)
    (h : ∀ b : target u c d, ∀ x ∈ covariantModule hE hl D,
      b.val • x ∈ covariantModule hE hl D)
    (g : G) (l j : Coordinate V)
    (he : ∀ k : G, read l (u (g * k)) = read j (u k))
    (m : Ω ⊗[ℂ] ↥(covariantModule hE hl D)) :
    (covariantTranslate hE hs hl D g).baseChange Ω
        ((sectionCoefficientAction u c d (covariantModule hE hl D) h (some l)).baseChange Ω m) =
      (sectionCoefficientAction u c d (covariantModule hE hl D) h (some j)).baseChange Ω
        ((covariantTranslate hE hs hl D g).baseChange Ω m) := by
  induction m using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul z f =>
      simp only [LinearMap.baseChange_tmul]
      rw [section_translate_entry hE hs hl D u c d h g l j he f]

end BMSZ.Theory.LeviExtension.CompactBase
