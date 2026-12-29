import CombUnipotent.Symmetric.MarkedClassCoordinates
import CombUnipotent.Symmetric.MarkedRegularFamily
import CombUnipotent.Symmetric.MarkedTopComparison

/-! # Simple representatives and continuity of character families -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Theory BMSZ.Counting.Symmetric.Marked
open BMSZ.Counting.Symmetric.Marked.Cartan BMSZ.Counting.Symmetric.Marked.FiniteIrrep
attribute [local instance 100] LieRing.ofAssociativeRing

theorem underlying_representative {G : Type} [Group G] [TopologicalSpace G] [IsMulCommutative G]
    {A : Set (Action G)} (h : ClassConditions A) (P : simpleClasses A) (X : SimpleObject A)
    (hX : topClass X = P) :
    letI := h.finite X; (ofSimple X.val X.property.2).classOf = (continuousClassEquiv h P).val := by
  subst P
  rfl

theorem underlying_injective {G : Type} [Group G] [TopologicalSpace G] [IsMulCommutative G]
    {A : Set (Action G)} (h : ClassConditions A) (P Q : simpleClasses A)
    (he : (continuousClassEquiv h P).val = (continuousClassEquiv h Q).val) :
    P = Q := by
  apply (continuousClassEquiv h).injective
  exact Subtype.ext he

theorem underlying_lift {G : Type} [Group G] [TopologicalSpace G] [IsMulCommutative G]
    {A : Set (Action G)} (h : ClassConditions A) (p : IrrepClasses G)
    (hc : Continuous (FiniteIrrep.characterEquiv G p)) :
    (continuousClassEquiv h ((continuousClassEquiv h).symm ⟨p, hc⟩)).val = p := by
  exact congrArg Subtype.val ((continuousClassEquiv h).apply_symm_apply ⟨p, hc⟩)

theorem underlying_action {G : Type} [Group G] [TopologicalSpace G] [IsMulCommutative G]
    {A : Set (Action G)} (h : ClassConditions A) (P : simpleClasses A) (X : SimpleObject A)
    (hX : topClass X = P) (g : G) (v : X.val.V) :
    X.val.act g v = FiniteIrrep.characterEquiv G (continuousClassEquiv h P).val g • v := by
  subst P
  exact continuousClassEquiv_action h X g v

theorem underlying_include {G : Type} [Group G] [TopologicalSpace G] [IsMulCommutative G]
    {A : Set (Action G)} (h : ClassConditions A) {A' : Set (Action G)} (h' : ClassConditions A')
    (j : A ⊆ A') {J : Type} (P : J → simpleClasses A) :
    (fun t ↦ (continuousClassEquiv h' (includeClasses j (P t))).val) = (fun t ↦ (continuousClassEquiv h (P t)).val) := by
  funext t
  exact congrArg Subtype.val (continuousClassEquiv_include h h' j (P t))

end BMSZ.Counting.Symmetric.Marked.Cartan
