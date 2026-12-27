import CombUnipotent.Theory.FineMatrixSections

/-! # Ordinary and genuine exterior multiplicities of the actual flag induction -/

noncomputable section

namespace BMSZ.Theory.FineMatrix
open BMSZ.Orbit
open GLUnitary (standard)
open GoodUnitary (Slots)
open ClassicalSpace (Coord)
open Matrix
open scoped Classical ComplexConjugate

open FineExterior (Compact Half conjugate conjugate_continuous)
open GLUnitary (realCharacter realCharacter_continuous chi cover)
open TypeA
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {C : ClassicalSpace V} {n : ℕ} {b : DualPart}
namespace Model
variable (D : Model C G) (F : Frame C n) (e : Fin n ≃ Slots b)

variable {hb : b.SortedGE} (p : AR (diagram b hb))

/-- The scalar character prescribed by (2.4) on the flag stabilizer. -/
def signs : D.parabolic F e →* ℂ := (realCharacter p).comp (D.levi F e)

variable [TopologicalSpace G] [IsTopologicalGroup G] (hc : D.Coefficients)
    {χ : D.compact →* ℂ}

include hc in
theorem signs_continuous : Continuous (D.signs F e p) :=
  (realCharacter_continuous p).comp (D.levi_continuous F e hc)

/-- The choice of the actual projection of the parabolic to the
Cartesian square (2.6). The last equation fixes which of the two
fourth-root conventions is being used over determinant minus one. -/
structure Lift (χ : D.compact →* ℂ) where
  map : D.parabolic F e →* cover (Slots b)
  cont : Continuous map
  over : ∀ q, GLUnitary.projection _ (map q) = (D.levi F e q).val
  phase : ∀ h : (D.parabolic F e).comap D.compact.subtype,
    chi _ (map (FineSections.toParabolic _ _ h)) = χ h.val

variable {D F e}

omit [IsTopologicalGroup G] in
theorem Lift.compact (u : D.Lift F e χ) (hs : Half (D.rho F) χ)
    (h : (D.parabolic F e).comap D.compact.subtype) :
    u.map (FineSections.toParabolic _ _ h) = (D.projection F e).lift hs h :=
  Subtype.ext (Prod.ext (u.over _) (Units.ext (u.phase h)))

/-- The genuine (2.6) character multiplying the real block signs. -/
def Lift.signs (u : D.Lift F e χ) : D.parabolic F e →* ℂ :=
  ((chi _).comp u.map) * D.signs F e p

include hc in
theorem Lift.signs_continuous (u : D.Lift F e χ) : Continuous (u.signs p) :=
  (GLUnitary.chi_continuous.comp u.cont).mul (D.signs_continuous F e p hc)

variable {X : Action G} {A : CharacterSpace G}
    [SecondCountableTopology D.compact] [CompactSpace D.compact]
    [MeasurableSpace D.compact] [BorelSpace D.compact]
    (B : Compact A D.compact.subtype)

/-- The family on the first orthogonal factor. It does not depend on
the block decomposition, the painting or the real exponents. -/
def ordinaryFamily (D : Model C G) [SecondCountableTopology D.compact] [CompactSpace D.compact]
    [MeasurableSpace D.compact] [BorelSpace D.compact] (F : Frame C n) (hc : D.Coefficients)
    (B : Compact A D.compact.subtype) : FineExterior.Family A :=
  B.exterior (D.rho F) 1 (D.rho_continuous F hc) continuous_const

/-- The single metaplectic family with the positive square-root convention. -/
def genuineFamily (D : Model C G) [SecondCountableTopology D.compact] [CompactSpace D.compact]
    [MeasurableSpace D.compact] [BorelSpace D.compact] (F : Frame C n) (hc : D.Coefficients)
    (B : Compact A D.compact.subtype) {χ : D.compact →* ℂ} (hχ : Continuous χ) :
    FineExterior.Family A :=
  B.exterior (conjugate (D.rho F)) χ (conjugate_continuous (D.rho_continuous F hc)) hχ

theorem ordinary (Z : Sections D.compact (D.parabolic F e) (D.signs F e p) X) :
    FineExterior.Model X (D.ordinaryFamily F hc B) :=
  .ordinary B (D.projection F e) p
    (Z.picture (D.parabolic_closed F e hc) (D.signs_continuous F e p hc))
    (D.rho_continuous F hc)

theorem genuine (u : D.Lift F e χ) (hs : Half (D.rho F) χ) (hχ : Continuous χ)
    (Z : Sections D.compact (D.parabolic F e) (u.signs p) X) :
    FineExterior.Model X (D.genuineFamily F hc B hχ) := by
  apply FineExterior.Model.genuine B (D.projection F e) p hs _ (D.rho_continuous F hc) hχ
  have hh := Z.picture (D.parabolic_closed F e hc) (u.signs_continuous p hc)
  simp only [Lift.signs,MonoidHom.mul_apply,MonoidHom.comp_apply,u.compact hs] at hh
  exact hh

variable {δ : D.parabolic F e →* ℝ}

theorem ordinary_twist (Z : Sections D.compact (D.parabolic F e)
    (Sections.twist δ (D.signs F e p)) X) (hp : ∀ q, 0 < δ q) (hδ : Continuous δ) :
    FineExterior.Model X (D.ordinaryFamily F hc B) :=
  .ordinary B (D.projection F e) p
    (Z.twistPicture (D.parabolic_closed F e hc) hp hδ (D.signs_continuous F e p hc))
    (D.rho_continuous F hc)

theorem genuine_twist (u : D.Lift F e χ) (hs : Half (D.rho F) χ) (hχ : Continuous χ)
    (Z : Sections D.compact (D.parabolic F e) (Sections.twist δ (u.signs p)) X)
    (hp : ∀ q, 0 < δ q) (hδ : Continuous δ) :
    FineExterior.Model X (D.genuineFamily F hc B hχ) := by
  apply FineExterior.Model.genuine B (D.projection F e) p hs _ (D.rho_continuous F hc) hχ
  have hh := Z.twistPicture (D.parabolic_closed F e hc) hp hδ (u.signs_continuous p hc)
  simp only [Lift.signs,MonoidHom.mul_apply,MonoidHom.comp_apply,u.compact hs] at hh
  exact hh

end Model

end BMSZ.Theory.FineMatrix
