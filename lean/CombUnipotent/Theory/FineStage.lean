import CombUnipotent.Theory.FineStageAligned

/-! # The two fine multiplicities for the stages computing the actual quotient -/

noncomputable section

namespace BMSZ.Theory.FineStage
open Analysis.OpenCell.Compact
open FineExterior (Picture RightFinite)
open scoped Classical

open BMSZ.Orbit
open GoodUnitary (Slots)
open GLPrincipal (Factors upper bottom splitCharacter)
open GLUnitary (twist line)
open FineMatrix (Frame Model)
open Counting Counting.BlockSigns
open FineSections (toParabolic)
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {C : ClassicalSpace V} {n : ℕ} {xs : DualPart} {s : Analysis.Kind}
variable [TopologicalSpace G] [IsTopologicalGroup G] {h : DualOrbit xs (root s)}
    {a : Bad.PAP (badDiagram h) s} {Y Z : Action G}
variable {D : Model C G} {F : Frame C (nb xs s)} {e : Fin (nb xs s) ≃ Slots (bad xs s)}
    {ζ : D.parabolic F e →* ℂ} {P : GLPrincipal.Stages h a Y Z} [CompactSpace D.compact]

open FineExterior (Compact Half)

variable {A : CharacterSpace G} [SecondCountableTopology D.compact]
    [MeasurableSpace D.compact] [BorelSpace D.compact]
    (B : Compact A D.compact.subtype) (hc : D.Coefficients)

/-- The full series and the ordinary quotient have a common test
family, using the section spaces of the quotient construction only. -/
theorem Aligned.ordinary (d : Aligned D F e 1 P) :
    FineExterior.Model Y (D.ordinaryFamily F hc B) ∧
    FineExterior.Model Z (D.ordinaryFamily F hc B) := by
  obtain ⟨R,T⟩ := d.pictures hc continuous_const
  let Q := FineRefine.projection D F e (numbering h a)
  constructor
  · apply FineExterior.Model.ordinary B Q (FineCartan.paint _ (FineCartan.rank h a)) _
      (D.rho_continuous F hc)
    have he : fullValue D F e 1 (splitCharacter h a) =
        fun k ↦ GLUnitary.realCharacter (FineCartan.paint _ (FineCartan.rank h a)) (Q.q k) := by
      funext k
      exact (one_mul _).trans (FineRefine.split_restriction D h a F e k)
    exact he ▸ R
  · apply FineExterior.Model.ordinary B (D.projection F e)
      (b := bad xs s) (hb := h.gl_sorted) (underlying (badDiagram h) s a) _ (D.rho_continuous F hc)
    have he : bottomValue D F e 1 h a = fun k ↦
        GLUnitary.realCharacter (xs := bad xs s) (hs := h.gl_sorted)
          (underlying (badDiagram h) s a) ((D.projection F e).q k) :=
      funext fun _ ↦ one_mul _
    exact he ▸ T

variable {χ : D.compact →* ℂ}

/-- The identical two stages with the single positive-root convention
for the metaplectic lift of the outer Levi. -/
theorem Aligned.genuine (u : D.Lift F e χ) (hs : Half (D.rho F) χ) (hχ : Continuous χ)
    (d : Aligned D F e ((GLUnitary.chi _).comp u.map) P) :
    FineExterior.Model Y (D.genuineFamily F hc B hχ) ∧
    FineExterior.Model Z (D.genuineFamily F hc B hχ) := by
  obtain ⟨R,T⟩ := d.pictures hc (GLUnitary.chi_continuous.comp u.cont)
  let Q := FineRefine.projection D F e (numbering h a)
  constructor
  · apply FineExterior.Model.genuine B Q (FineCartan.paint _ (FineCartan.rank h a)) hs _
      (D.rho_continuous F hc) hχ
    have he : fullValue D F e ((GLUnitary.chi _).comp u.map) (splitCharacter h a) =
        fun k ↦ GLUnitary.chi _ (Q.lift hs k) *
          GLUnitary.realCharacter (FineCartan.paint _ (FineCartan.rank h a)) (Q.q k) := by
      funext k
      exact congrArg₂ (· * ·) (u.phase (FineRefine.into D F e k))
        (FineRefine.split_restriction D h a F e k)
    exact he ▸ R
  · apply FineExterior.Model.genuine B (D.projection F e)
      (b := bad xs s) (hb := h.gl_sorted) (underlying (badDiagram h) s a) hs _ (D.rho_continuous F hc) hχ
    have he : bottomValue D F e ((GLUnitary.chi _).comp u.map) h a =
        fun k ↦ GLUnitary.chi _ ((D.projection F e).lift hs k) *
          GLUnitary.realCharacter (xs := bad xs s) (hs := h.gl_sorted)
            (underlying (badDiagram h) s a) ((D.projection F e).q k) :=
      funext fun k ↦ congrArg₂ (· * ·) (u.phase k) rfl
    exact he ▸ T

end BMSZ.Theory.FineStage
