import CombUnipotent.Theory.GLPrincipalCharacter

/-! # Principal series projection for the actual real rows of Counting 9.3 -/

noncomputable section

namespace BMSZ.Theory.GLPrincipal
open scoped Classical ComplexConjugate
open MeasureTheory

open GLUnitary (standard block signDet Piece realCharacter line)
open GoodUnitary (Slots)
open Matrix TypeA Orbit Counting.BlockSigns

variable {b : DualPart} {hb : b.SortedGE}

open GLUnitary (FromCharacter twist)
open Counting

variable {I : Type} {X : Action (Factors b)}

/-- The conventional positive inducing data in the compact picture
of a product of real general linear groups. -/
def positive (p : AR (diagram b hb)) (e : Slots b ≃ I)
    (M : FromCharacter (upper b) (character (parameter (chars p) e) e) X)
    (hδ : ∀ g, M.split.δ g = modulus g) : Data (upper b) (signs p) X where
  parameter := character (parameter (chars p) e) e
  model := M
  continuous := signs_continuous _
  positive g := by rw [hδ,character_parameter]

/-- The genuine case uses inflation and a common twist, with the same
integral and continuous linear section as the ordinary case. -/
theorem Data.inflated {G H : Type} [Group G] [TopologicalSpace G] [Group H]
    {B : Subgroup G} {χ : G →* ℂ} {Y : Action G}
    (D : Data B χ Y) (hf : D.Full) (u : H →* G) (τ : H →* ℂ) :
    (twist u τ Y).Quotient (line (τ * χ.comp u)) := by
  refine ⟨D.integral,?_,D.onto hf,D.integral.toLinearMap.isOpenMap_of_finiteDimensional
    (D.onto hf)⟩
  intro h v
  change Y.V at v
  change D.integral (τ h • Y.act (u h) v) = (τ h * χ (u h)) * D.integral v
  rw [map_smul,smul_eq_mul,D.integral_act,mul_assoc]

/-- Inflation to the GL parabolic gives the specific character in (2.4). -/
theorem Data.parabolic {p : AR (diagram b hb)} (D : Data (upper b) (signs p) X)
    (hf : D.Full) :
    (twist (GLUnitary.project b ℝ) 1 X).Quotient (line (realCharacter p)) := by
  simpa only [signs_project,one_mul] using D.inflated hf (GLUnitary.project b ℝ) 1

variable {xs : DualPart} {s : Analysis.Kind}

/-- The paper's ordered parameter, using the very same enumeration
as the signed Weyl orbit calculation. -/
def splitCharacter (h : DualOrbit xs (root s)) (a : Bad.PAP (badDiagram h) s) :
    upper (bad xs s) →* ℂ :=
  character (splitParam h a) (numbering h a)

/-- Positive principal series in the real block group for a split
Cartan label, in the exact coordinates of Proposition 9.3. -/
def splitData (h : DualOrbit xs (root s)) (a : Bad.PAP (badDiagram h) s)
    {Y : Action (Factors (bad xs s))}
    (M : FromCharacter (upper (bad xs s)) (splitCharacter h a) Y)
    (hδ : ∀ g, M.split.δ g = modulus g) :
    Data (upper (bad xs s)) (signs (hb := h.gl_sorted) (underlying _ s a)) Y :=
  positive (hb := h.gl_sorted) (underlying _ s a) (numbering h a) M hδ

/-- On the real branch, the GL quotient used before outer induction. -/
theorem split_quotient (h : DualOrbit xs (root s)) (a : Bad.PAP (badDiagram h) s)
    {Y : Action (Factors (bad xs s))}
    (M : FromCharacter (upper (bad xs s)) (splitCharacter h a) Y)
    (hδ : ∀ g, M.split.δ g = modulus g) (hf : (splitData h a M hδ).Full) :
    Y.Quotient (line (signs (hb := h.gl_sorted) (underlying _ s a))) :=
  (splitData h a M hδ).quotient hf

end BMSZ.Theory.GLPrincipal
