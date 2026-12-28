import CombUnipotent.Theory.SiegelResidualLower

/-! # The integral transpose into each actual lower full lift -/

noncomputable section

namespace BMSZ.Theory.SiegelResidual
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open SiegelFrobenius MeasureTheory

attribute [local instance] model_poly polynormable_quotient first_quotient full_smul full_t2
  dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
open Diagonal.Forms StarExact.IntegralTests
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} (P : F.SiegelFactors) (Z : F.Residue (Lower xs))
variable {L : Sections R} (B : Dual P L) (r : Lower xs)

def integral (e : Image P Z B r) : Pairing (Z.space r) (factor P).X :=
  ((scalar_pair (chart P).compact (B.compact.comp e.map)).form R.dk).flip

theorem integral_apply (e : Image P Z B r) (w : Z.space r) (x : (factor P).X) :
    integral P Z B r e w x =
      ∫ a, (chart P).compact x a * B.compact (e.map w) a ∂R.dk := rfl

theorem integral_continuous (e : Image P Z B r) :
    Continuous (fun z : Z.space r × (factor P).X ↦ integral P Z B r e z.1 z.2) := by
  have h := (scalar_pair (chart P).compact (B.compact.comp e.map)).continuous_form R.dk
  let φ := (scalar_pair (chart P).compact (B.compact.comp e.map)).form R.dk
  change Continuous ((fun z : (factor P).X × Z.space r ↦ φ z.1 z.2) ∘ Prod.swap)
  exact h.comp continuous_swap

theorem integral_adjoint (e : Image P Z B r) (g : R.G) (w : Z.space r) (x : (factor P).X) :
    integral P Z B r e w ((factor P).τ g x) = integral P Z B r e (row Z r g⁻¹ w) x := by
  rw [integral_apply,integral_apply,e.equivariant]
  exact SiegelCharacter.adjoint (chart P) B (P.natural _).continuous g x (e.map w)

/-- The classical smooth pairing is between opposite signatures. Neither
a pairing nor a map involving the principal series is part of these data. -/
structure SmoothDual (Z : F.Residue (Lower xs)) (r : Lower xs)
    (T : Set (R.G → ℂ)) where
  C : Pairing (Z.space (reverse r)) (Z.space r)
  paired : Paired (row Z (reverse r)) (row Z r) C
  smooth : OpenCell.Smoothing R.dg T (fun g ↦ row Z (reverse r) g) C.flip

structure Projection {T : Set (R.G → ℂ)} (c : SmoothDual Z r T)
    (e : Image P Z B (reverse r)) where
  map : (factor P).X →L[ℂ] Z.space r
  adjoint : ∀ w x, c.C w (map x) = integral P Z B (reverse r) e w x
  equivariant : ∀ g x, map ((factor P).τ g x) = row Z r g (map x)

abbrev Factor (T : Set (R.G → ℂ)) :=
  OpenCell.Factorization R.dg T (fun g ↦ (factor P).τ g)

theorem projection {T : Set (R.G → ℂ)} (c : SmoothDual Z r T)
    (h : Factor P T) (e : Image P Z B (reverse r)) :
    Nonempty (Projection P Z B r c e) := by
  have : BaireSpace (factor P).X := frechet_baire _
  have hy : @CompleteSpace (Z.space r) (IsTopologicalAddGroup.rightUniformSpace _) :=
    QuotientAddGroup.completeSpace_right _ (relations (Symplectic.source (Z.d r).ambient)).toAddSubgroup
  obtain ⟨p,hp,he⟩ := transpose (Y := Z.space r) (X := (factor P).X)
    hy
    c.paired (integral_continuous P Z B _ e) (integral_adjoint P Z B _ e) h c.smooth
  exact ⟨p,hp,he⟩

end BMSZ.Theory.SiegelResidual
