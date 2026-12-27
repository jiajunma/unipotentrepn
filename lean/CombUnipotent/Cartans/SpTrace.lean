import CombUnipotent.Cartans.SpRows
import CombUnipotent.Cartans.SpTransport

/-! # The symplectic and genuine source identities at arbitrary frames -/

noncomputable section

namespace BMSZ.Counting.CartanSp
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB
open scoped Classical

open Cartans Orbit Symbols Continuation

variable {xs : DualPart} {s : Analysis.Kind}
  {T A B G U V : Type} {t u c d l k : ℕ} {m : Bool}

theorem compare [Fintype T] [Fintype A] [Fintype B] [Fintype G] [Fintype U] [Fintype V]
    {e : B ⊕ G ≃ Space T A k} {f : U ⊕ V ≃ LayoutAxes t u c d l k}
    (v : ParameterFrame m e) (z : ParameterFrame m f) {L : Line (Cross U V)} (D : Ordered z L)
    (a : B ≃ U) (b : G ≃ V)
    (ht : v.data.t₁ = t) (hu : v.data.t₂ = u) (hc : v.data.c = c)
    (hd : v.data.d = d) (hl : v.data.a' = l) (w : Cross B G) :
    v.orbitLine.induced.character w = L.induced.character (Frame.transport a b w) := by
  have hp : Fintype.card T = Fintype.card (Fin t ⊕ Fin u) := by
    rw [← v.data.complex_count,ht,hu,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  have hq : Fintype.card A = Fintype.card ((Fin c ⊕ Fin d) ⊕ Fin l) := by
    rw [← v.data.split_count,hc,hd,hl]
    simp
  let p := Fintype.equivOfCardEq hp
  let q := Fintype.equivOfCardEq hq
  rw [← D.character]
  apply ParameterFrame.orbit_character p q a b v z _ w
  rw [data_orbit,D.data]
  obtain ⟨h₁,h₂,h₃⟩ := Assignment.base_counts (Fin t) (Fin u) (Fin c) (Fin d) (Fin l)
  simp only [Fintype.card_fin] at h₁ h₂ h₃
  exact Assignment.match_counts _ _ v.data _ p q
    (ht.trans h₁.symm) (hc.trans h₂.symm) (hd.trans h₃.symm)

abbrev AxisB (xs : DualPart) (s : Analysis.Kind) := (Bpart xs s).I
abbrev AxisG (xs : DualPart) (s : Analysis.Kind) := (Gpart xs s).I

abbrev rankB (xs : DualPart) (s : Analysis.Kind) := Fintype.card (AxisB xs s)
abbrev rankG (xs : DualPart) (s : Analysis.Kind) := Fintype.card (AxisG xs s)
abbrev signature (xs : DualPart) (s : Analysis.Kind) := (rankG xs s,rankG xs s)

def restrict (xs : DualPart) (s : Analysis.Kind) :
    integralPair xs s →* Cross (AxisB xs s) (AxisG xs s) :=
  (factorGroup _).subtype.prodMap (factorGroup _).subtype

theorem restrict_injective : Function.Injective (restrict xs s) :=
  prod_inj Subtype.val_injective Subtype.val_injective

variable [Fintype T] [Fintype A]

/-- Restriction on the half-integral bad factor in type C. -/
theorem frame_C (h : DualOrbit xs (root .C)) (i : Branch)
    {e : AxisB xs .C ⊕ AxisG xs .C ≃ Space T A k}
    (v : ParameterFrame false e) (w : integralPair xs .C) :
    v.orbitLine.induced.character (restrict xs .C w) =
      sources h i (signature xs .C) (rowC v.entry) w := by
  let z := v.entry
  let a : AxisB xs .C ≃ CBad z.u z.l := Fintype.equivOfCardEq
    ((badC_rank z.u z.l).trans z.bad).symm
  let b : AxisG xs .C ≃ CGood z.t k z.c z.d := Fintype.equivOfCardEq
    ((goodC_rank z.t k z.c z.d).trans z.good).symm
  refine (compare v _ (orderedC z.t z.u z.c z.d z.l k) a b rfl rfl rfl rfl rfl _).trans ?_
  erw [lineC,Line.prod_char]
  change (outer _ _).character (rename a w.1.val,rename b w.2.val) =
    sourceTrace (Bpart xs .C) (BadC z.u z.l) w.1 *
    sourceTrace (Gpart xs .C) (GoodC z.t k z.c z.d) w.2
  erw [char_outer,sourceTrace_eq (S := BadC z.u z.l) a,
    sourceTrace_eq (S := GoodC z.t k z.c z.d) b]
  rfl

/-- Restriction on the half-integral good factor in the genuine case. -/
theorem frame_M (h : DualOrbit xs (root .M)) (i : Branch)
    {e : AxisB xs .M ⊕ AxisG xs .M ≃ Space T A k}
    (v : ParameterFrame true e) (w : integralPair xs .M) :
    v.orbitLine.induced.character (restrict xs .M w) =
      sources h i (signature xs .M) (rowM v.entry) w := by
  let z := v.entry
  let a : AxisB xs .M ≃ MBad z.t z.c z.d := Fintype.equivOfCardEq
    ((badM_rank z.t z.c z.d).trans z.bad).symm
  let b : AxisG xs .M ≃ MGood z.u k z.l := Fintype.equivOfCardEq
    ((goodM_rank z.u k z.l).trans z.good).symm
  refine (compare v _ (orderedM z.t z.u z.c z.d z.l k) a b rfl rfl rfl rfl rfl _).trans ?_
  erw [lineM,Line.prod_char]
  change (outer _ _).character (rename a w.1.val,rename b w.2.val) =
    sourceTrace (Bpart xs .M) (BadM z.t z.c z.d) w.1 *
    sourceTrace (Gpart xs .M) (GoodM z.u k z.l) w.2
  erw [char_outer,sourceTrace_eq (S := BadM z.t z.c z.d) a,
    sourceTrace_eq (S := GoodM z.u k z.l) b]
  rfl

end BMSZ.Counting.CartanSp
