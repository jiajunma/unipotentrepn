import CombUnipotent.Theory.FineRefineCharacter

/-! # A common compact family for the nested principal series and parabolic quotient -/

noncomputable section

namespace BMSZ.Theory.FineRefine
open BMSZ.Orbit
open GoodUnitary (Slots)
open GLUnitary (standard Piece project)
open GLPrincipal (upper)
open Counting Counting.BlockSigns FineMatrix FineCartan
open scoped Classical Matrix

open FineExterior (Compact Half)
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {C : ClassicalSpace V} {n : ℕ} {xs : DualPart} {s : Analysis.Kind}
variable {D : Model C G} {A : CharacterSpace G} {X : Action G}
    (h : DualOrbit xs (root s)) (a : Bad.PAP (badDiagram h) s)
    {F : Frame C (nb xs s)} {e : Fin (nb xs s) ≃ Slots (bad xs s)}
    [TopologicalSpace G] [IsTopologicalGroup G] (hc : D.Coefficients)
    [SecondCountableTopology D.compact] [CompactSpace D.compact]
    [MeasurableSpace D.compact] [BorelSpace D.compact]
    (B : Compact A D.compact.subtype)

/-- The ordinary principal series on the refined flag, using exactly
the given block ordering of the parabolic quotient. -/
theorem ordinary (Z : Sections D.compact (minimal D F e) (split D h a F e) X) :
    FineExterior.Model X (D.ordinaryFamily F hc B) := by
  let Q := projection D F e (numbering h a)
  apply FineExterior.Model.ordinary B Q (paint _ (rank h a)) _ (D.rho_continuous F hc)
  exact (funext (split_restriction D h a F e)) ▸
    Z.picture (minimal_closed D F e hc) (split_continuous D h a F e hc)

variable {χ : D.compact →* ℂ} (u : D.Lift F e χ)

/-- The character on the nested flag uses the restriction of the
given GL covering map. No second choice of lift is needed. -/
def genuineSplit :=
  ((GLUnitary.chi _).comp (u.map.comp (inclusion D F e))) * split D h a F e

omit [IsTopologicalGroup G] [SecondCountableTopology D.compact]
  [CompactSpace D.compact] [MeasurableSpace D.compact] [BorelSpace D.compact] in
theorem genuine_formula (g : minimal D F e) :
    genuineSplit h a u g =
      (Real.sqrt (GLPrincipal.modulus (factors D F e g)) : ℂ) *
      u.signs (hb := h.gl_sorted) (underlying _ s a) (inclusion D F e g) := by
  rw [genuineSplit,MonoidHom.mul_apply,split_formula,mul_left_comm]
  rfl

/-- The metaplectic principal series uses the same compact line
and the same positive-grade determinant as its quotient. -/
theorem genuine (hs : Half (D.rho F) χ) (hχ : Continuous χ)
    (Z : Sections D.compact (minimal D F e) (genuineSplit h a u) X) :
    FineExterior.Model X (D.genuineFamily F hc B hχ) := by
  let Q := projection D F e (numbering h a)
  apply FineExterior.Model.genuine B Q (paint _ (rank h a)) hs _ (D.rho_continuous F hc) hχ
  have hi : Continuous (inclusion D F e) := continuous_subtypeVal.subtype_mk _
  have ht : Continuous (genuineSplit h a u) :=
    (GLUnitary.chi_continuous.comp (u.cont.comp hi)).mul (split_continuous D h a F e hc)
  have he : (fun k ↦ genuineSplit h a u (FineSections.toParabolic _ _ k)) =
      fun k ↦ GLUnitary.chi _ (Q.lift hs k) *
        GLUnitary.realCharacter (paint _ (rank h a)) (Q.q k) :=
    funext fun k ↦ congrArg₂ (· * ·) (u.phase (into D F e k)) (split_restriction D h a F e k)
  exact he ▸ Z.picture (minimal_closed D F e hc) ht

end BMSZ.Theory.FineRefine
