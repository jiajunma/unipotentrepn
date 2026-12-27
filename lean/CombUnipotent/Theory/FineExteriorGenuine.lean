import CombUnipotent.Theory.FineExteriorCover
import CombUnipotent.Theory.FineExteriorFamily
import CombUnipotent.Theory.FineExteriorSections

/-! # The genuine fine compact types of the metaplectic group -/

noncomputable section

namespace BMSZ.Theory.FineExterior
open scoped Classical

open BMSZ.Orbit
open GoodUnitary (Slots)
open GLUnitary (standard block signDet Piece realCharacter)
open Matrix TypeA
variable {b : DualPart} {hb : b.SortedGE} {I : Type} [LinearOrder I] [Fintype I]

variable {H K : Type} [Group H] [Group K] {e : I ≃ Slots b} {r : H →* K}
    {ρ : K →* Matrix I I ℂ} {χ : K →* ℂ}

open scoped ComplexConjugate

/-- For the positive half determinant, take the conjugate standard
representation before forming exterior powers. -/
def conjugate (ρ : K →* Matrix I I ℂ) : K →* Matrix I I ℂ :=
  ((starRingEnd ℂ).mapMatrix).toMonoidHom.comp ρ

theorem conjugate_continuous [TopologicalSpace K] (hρ : Continuous ρ) :
    Continuous (conjugate ρ) :=
  hρ.matrix_map Complex.continuous_conj

/-- Conjugation fixes the projected real Levi entrywise. -/
def Projection.conjugate (Q : Projection e r ρ) :
    Projection e r (FineExterior.conjugate ρ) where
  q := Q.q
  orth := Q.orth
  onto := Q.onto
  matrix h := by
    ext j k
    change conj (ρ (r h) j k) = _
    rw [Q.matrix]
    exact Complex.conj_ofReal _

/-- The deck element acts by minus the identity in every exterior degree. -/
theorem deck_type (z : K) (hz : ρ z = 1) (hχ : χ z = -1)
    (l : Fin (Fintype.card I + 1)) (v : (types (conjugate ρ) χ l).V) :
    (types (conjugate ρ) χ l).act z v = -v := by
  have he : conjugate ρ z = 1 := by
    unfold conjugate
    rw [MonoidHom.comp_apply,hz,map_one]
  let d := Fintype.card I - l.val
  let y : Coords I d := v
  change χ z • coordinates I d
    (exteriorPower.map d (conjugate ρ z).mulVecLin ((coordinates I d).symm y)) = -y
  rw [he,hχ,Matrix.mulVecLin_one,exteriorPower.map_id,LinearMap.id_apply,
    LinearEquiv.apply_symm_apply,neg_one_smul]

/-- The metaplectic family for the twist whose square is the determinant. -/
theorem Compact.genuine_one {G : Type} [Group G] [TopologicalSpace K]
    [IsTopologicalGroup K] [SecondCountableTopology K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {A : CharacterSpace G} {i : K →* G} {X : Action G}
    (C : Compact A i) (Q : Projection e r ρ) (p : AR (diagram b hb)) (hs : Half ρ χ)
    (P : Picture i r (fun h ↦ GLUnitary.chi _ (Q.lift hs h) * realCharacter p (Q.q h)) X)
    (hρ : Continuous ρ) (hχ : Continuous χ) :
    (C.exterior (conjugate ρ) χ (conjugate_continuous hρ) hχ).Admissible X ∧
      (C.exterior (conjugate ρ) χ (conjugate_continuous hρ) hχ).degree X = 1 :=
  C.exterior_one Q.conjugate p χ P _ _

end BMSZ.Theory.FineExterior
