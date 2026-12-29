import CombUnipotent.Symmetric.MarkedTopFamilyRegular
import CombUnipotent.Symmetric.MarkedChartLinear
import CombUnipotent.Symmetric.MarkedChartSheets
import CombUnipotent.Symmetric.MarkedSheetHomeo

/-! # Continuity on the matrix charts and reconstruction on simple classes -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting BMSZ.Counting.Symmetric BMSZ.Counting.Symmetric.Marked
open BMSZ.Counting.Symmetric.Marked.Cartan BMSZ.Counting.Symmetric.Marked.FiniteIrrep
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory BMSZ.Counting.Symmetric.Marked.Frame
open BMSZ.Counting.Standard BMSZ.Counting.Standard.UnitaryBlocks
open BMSZ.UnitaryFock Covariant Covariant.Signature

theorem top_coordinate_action {G : Type} [Group G] [TopologicalSpace G] [IsMulCommutative G]
    {A : Set (Action G)} (h : ClassConditions A) (P : simpleClasses A)
    {H : Type} [Group H] [IsMulCommutative H] (e : H ≃* G) (X : SimpleObject A)
    (hX : topClass X = P) (y : H) (v : X.val.V) :
    X.val.act (e y) v = FiniteIrrep.coordinates e (continuousClassEquiv h P).val y • v := by
  exact underlying_action h P X hX (e y) v

theorem top_coordinate_line {G : Type} [Group G] [TopologicalSpace G] [IsMulCommutative G]
    {A : Set (Action G)} (h : ClassConditions A) (P : simpleClasses A)
    (χ : G →* ℂ) (he : FiniteIrrep.characterEquiv G (continuousClassEquiv h P).val = χ) :
    ∃ hc : Continuous χ, P = topClass (A := A)
      ⟨lineAction χ, h.lines χ hc, lineAction_simple χ⟩ := by
  subst χ
  exact ⟨(continuousClassEquiv h P).property,
    ((continuousClassEquiv h).symm_apply_apply P).symm⟩

theorem top_coordinate_read {G : Type} [Group G] [TopologicalSpace G] [IsMulCommutative G]
    {A : Set (Action G)} (h : ClassConditions A) (P : simpleClasses A)
    {H : Type} [Group H] [IsMulCommutative H] (e : H ≃* G) (χ : H →* ℂ)

    (he : (continuousClassEquiv h P).val = (FiniteIrrep.line (χ.comp e.symm.toMonoidHom)).classOf) :
    FiniteIrrep.characterEquiv G (continuousClassEquiv h P).val = χ.comp e.symm.toMonoidHom := by
  rw [he]
  exact FiniteIrrep.character_line (χ.comp e.symm.toMonoidHom)

theorem top_coordinate_ext {G : Type} [Group G] [TopologicalSpace G] [IsMulCommutative G]
    {A : Set (Action G)} (h : ClassConditions A) (P : simpleClasses A)
    {H : Type} [Group H] [IsMulCommutative H] (e : H ≃* G) (Q : simpleClasses A) :
    (∀ y : H, FiniteIrrep.coordinates e (continuousClassEquiv h P).val y =
      FiniteIrrep.coordinates e (continuousClassEquiv h Q).val y) ↔ P = Q := by
  constructor
  · intro hPQ
    apply underlying_injective h P Q
    apply (FiniteIrrep.coordinates e).injective
    exact MonoidHom.ext hPQ
  · rintro rfl
    intro y
    rfl

end BMSZ.Counting.Symmetric.Marked.Cartan
