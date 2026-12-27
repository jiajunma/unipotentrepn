import CombUnipotent.Theory.FineSectionsGlobal

/-! # Global smooth induction suffices for the linear quotient -/

noncomputable section

namespace BMSZ.Theory.FineSections
open Analysis.OpenCell.Compact
open FineExterior (RightFinite)
open scoped Classical

open GLPrincipal
open GLUnitary (FromCharacter line)
open Counting Counting.BlockSigns Orbit
variable {b : DualPart} {xs : DualPart} {s : Analysis.Kind}

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {X : Action G} {Q : Subgroup G} {χ : G →* ℂ}

/-- The positive principal series meets the compact extension
hypothesis by descent from the product coordinates. -/
theorem global_full (D : GLPrincipal.Data Q χ X) (hQ : IsClosed (Q : Set G))
    (hδ : Continuous D.model.split.δ) (hs : Global D.model) : D.Full := by
  have : CompactSpace ↥(Q ⊓ D.model.K : Subgroup G) :=
    isCompact_iff_compactSpace.mp
      ((isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace D.model.K)).inter_left hQ)
  refine D.full_of_normalized (hδ.comp (continuous_subtypeVal.subtype_mk _)) ?_
  have hc : Continuous D.parameter := by
    rw [show (D.parameter : Q → ℂ) =
      (fun q ↦ (Real.sqrt (D.model.split.δ q) : ℂ) * χ q) from funext D.positive]
    exact (Complex.continuous_ofReal.comp hδ.sqrt).mul (D.continuous.comp continuous_subtypeVal)
  intro f hf hr he
  apply extends_global D.model hQ hδ hc hs f hf hr
  intro s k
  exact he ⟨s.val.val,s.prop,s.val.prop⟩ k

/-- The normalized section model for the split Cartan parameter
produces the exact line quotient without any compact extension input. -/
theorem global_projection (h : DualOrbit xs (root s)) (a : Bad.PAP (badDiagram h) s)
    {Y : Action (Factors (bad xs s))}
    (M : FromCharacter (upper (bad xs s)) (splitCharacter h a) Y)
    (hδ : ∀ g, M.split.δ g = GLPrincipal.modulus g) (hs : Global M) :
    Y.Quotient (line (signs (hb := h.gl_sorted) (underlying _ s a))) := by
  have hd : Continuous M.split.δ := (funext hδ).symm ▸ modulus_continuous _
  exact split_quotient h a M hδ (global_full (splitData h a M hδ) (upper_closed _) hd hs)

end BMSZ.Theory.FineSections
