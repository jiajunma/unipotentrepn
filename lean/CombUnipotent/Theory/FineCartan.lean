import CombUnipotent.Theory.FineCartanCharacter

/-! # The compact model of the ordered minimal principal series -/

noncomputable section

namespace BMSZ.Theory.FineCartan
open BMSZ.Orbit
open GoodUnitary (Slots)
open GLUnitary (standard Piece)
open Counting Counting.BlockSigns TypeA FineMatrix
open scoped Classical

open FineExterior (Compact Half)
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {C : ClassicalSpace V} {n : ℕ} {xs : DualPart} {s : Analysis.Kind}

variable (D : Model C G) (F : Frame C n)

/-- The character on the minimal classical parabolic, in ordered
split coordinates. -/
def parameter (x : Param (Fin n)) : D.parabolic F (index n) →* ℂ :=
  (character x).comp (D.levi F (index n))

variable [TopologicalSpace G] [IsTopologicalGroup G] (hc : D.Coefficients)

include hc in
theorem parameter_continuous (x : Param (Fin n)) : Continuous (parameter D F x) :=
  (character_continuous x).comp (D.levi_continuous F _ hc)

variable {D} {A : CharacterSpace G} {X : Action G}
    [SecondCountableTopology D.compact] [CompactSpace D.compact]
    [MeasurableSpace D.compact] [BorelSpace D.compact]
    (B : Compact A D.compact.subtype)
    (h : DualOrbit xs (root s)) (a : Bad.PAP (badDiagram h) s)
    {Y : Frame C (nb xs s)} {χ : D.compact →* ℂ}

/-- The principal series and its parabolic quotient use the same
ordinary exterior family. -/
theorem ordinary (Z : Sections D.compact (D.parabolic Y (index _))
    (parameter D Y (splitParam h a)) X) :
    FineExterior.Model X (D.ordinaryFamily Y hc B) := by
  let Q := D.projection Y (index _)
  apply FineExterior.Model.ordinary B Q (paint _ (rank h a)) _ (D.rho_continuous Y hc)
  have he : (fun k ↦ parameter D Y (splitParam h a) (FineSections.toParabolic _ D.compact k)) =
      fun k ↦ GLUnitary.realCharacter (paint _ (rank h a)) (Q.q k) :=
    funext fun k ↦ split_restrict h a (Q.orth k)
  exact he ▸ Z.picture (D.parabolic_closed Y _ hc) (parameter_continuous D Y hc _)

/-- The compact half determinant is the same in the two models on
the metaplectic cover. -/
theorem genuine (u : D.Lift Y (index _) χ) (hs : Half (D.rho Y) χ) (hχ : Continuous χ)
    (Z : Sections D.compact (D.parabolic Y (index _))
      (((GLUnitary.chi _).comp u.map) * parameter D Y (splitParam h a)) X) :
    FineExterior.Model X (D.genuineFamily Y hc B hχ) := by
  let Q := D.projection Y (index _)
  apply FineExterior.Model.genuine B Q (paint _ (rank h a)) hs _ (D.rho_continuous Y hc) hχ
  let b := ((GLUnitary.chi _).comp u.map) * parameter D Y (splitParam h a)
  have hb : Continuous b :=
    (GLUnitary.chi_continuous.comp u.cont).mul (parameter_continuous D Y hc _)
  have he : (fun k ↦ b (FineSections.toParabolic _ D.compact k)) =
      fun k ↦ GLUnitary.chi _ (Q.lift hs k) *
        GLUnitary.realCharacter (paint _ (rank h a)) (Q.q k) :=
    funext fun k ↦ congrArg₂ (· * ·) (u.phase k) (split_restrict h a (Q.orth k))
  exact he ▸ Z.picture (D.parabolic_closed Y _ hc) hb

end BMSZ.Theory.FineCartan
