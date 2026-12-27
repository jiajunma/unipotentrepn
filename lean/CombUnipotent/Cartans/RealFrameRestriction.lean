import CombUnipotent.Cartans.EvenOrientation

/-! # The double-coset index as a genuine orbit set after restriction -/

noncomputable section

namespace BMSZ.Counting.CartanD.Restriction
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

variable {W : Type} [Group W] (J : Subgroup W) (X : Type) [MulAction W X]

abbrev Cuts := Σ z : MulAction.orbitRel.Quotient W X,
  BiOrbit.Quotient J (MulAction.stabilizer W z.out)

variable {X}

def forget : MulAction.orbitRel.Quotient J X → MulAction.orbitRel.Quotient W X :=
  Quotient.lift (Quotient.mk _) fun _ _ ⟨j,hj⟩ ↦ Quotient.sound ⟨j.val,hj⟩

def toOrbit (z : Cuts J X) : MulAction.orbitRel.Quotient J X :=
  Quotient.mk _ (z.2.out • z.1.out)

theorem forget_toOrbit (z : Cuts J X) : forget J (toOrbit J z) = z.1 :=
  (show forget J (toOrbit J z) = Quotient.mk _ z.1.out from
    Quotient.sound ⟨z.2.out,rfl⟩).trans (Quotient.out_eq z.1)

theorem toOrbit_injective : Function.Injective (toOrbit (X := X) J) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ h
  have he : x = y := (forget_toOrbit J ⟨x,a⟩).symm.trans
    ((congrArg (forget J) h).trans (forget_toOrbit J ⟨y,b⟩))
  subst y
  have h' : ∃ j : J, j.val • (a.out • x.out) = b.out • x.out := Quotient.eq.mp h.symm
  have hab := (piece_eq J x.out a.out b.out).mpr h'
  rw [BiOrbit.out_eq',BiOrbit.out_eq'] at hab
  rw [hab]

theorem toOrbit_surjective : Function.Surjective (toOrbit (X := X) J) := by
  rintro ⟨x⟩
  let y : MulAction.orbitRel.Quotient W X := Quotient.mk _ x
  obtain ⟨u,hu⟩ : ∃ u : W, u • y.out = x := Quotient.eq.mp (Quotient.out_eq y).symm
  let a := BiOrbit.mk J (MulAction.stabilizer W y.out) u
  obtain ⟨j,hj⟩ := (piece_eq J y.out u a.out).mp (BiOrbit.out_eq' a).symm
  rw [hu] at hj
  exact ⟨⟨y,a⟩,Quotient.sound ⟨j,hj⟩⟩

def orbits (J : Subgroup W) (X : Type) [MulAction W X] :
    Cuts J X ≃ MulAction.orbitRel.Quotient J X :=
  Equiv.ofBijective (toOrbit J) ⟨toOrbit_injective J,toOrbit_surjective J⟩

end BMSZ.Counting.CartanD.Restriction
