import CombUnipotent.Cartans.SpOrbits

/-! # Finiteness of symplectic cross orbits and arbitrary choices of representatives -/

noncomputable section

namespace BMSZ.Counting.CartanSp
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB
open scoped Classical

variable {m : Bool} {b g : ℕ}

def Label.code (z : Label m b g) :
    Fin (b+g+1) × Fin (b+g+1) × Fin (b+g+1) × Fin (b+g+1) × Fin (b+g+1) × Fin (b+g+1) := by
  have hs : 2*(z.t+z.u) + (z.c+z.d+z.l) + z.k = b+g := z.shape.size
  exact (⟨z.t,by omega⟩,⟨z.u,by omega⟩,⟨z.c,by omega⟩,⟨z.d,by omega⟩,
    ⟨z.l,by omega⟩,⟨z.k,by omega⟩)

instance : Finite (Label m b g) :=
  Finite.of_injective Label.code fun _ _ h ↦
    Label.ext (congrArg (fun z ↦ z.1.val) h) (congrArg (fun z ↦ z.2.1.val) h)
      (congrArg (fun z ↦ z.2.2.1.val) h) (congrArg (fun z ↦ z.2.2.2.1.val) h)
      (congrArg (fun z ↦ z.2.2.2.2.1.val) h) (congrArg (fun z ↦ z.2.2.2.2.2.val) h)

variable {B G : Type} [Fintype B] [Fintype G] {e : ∀ x : Forms B G, B ⊕ G ≃ x.coords}

@[instance_reducible] def allFinite (m : Bool) (e : ∀ x : Forms B G, B ⊕ G ≃ x.coords) : Fintype (All m e) := by
  have : Finite (All m e) := Finite.of_injective read read_injective
  exact Fintype.ofFinite _

/-- This choice only selects a frame. The comparison of characters holds for any such choice. -/
def rep (z : All m e) : ParameterFrame m (e z.1) := z.2.out.out

theorem rep_entry (z : All m e) : (rep z).entry = read z := by
  change ParameterFrame.pointEntry (Quotient.mk _ z.2.out.out) = ParameterFrame.orbitEntry z.2
  rw [Quotient.out_eq]
  exact congrArg ParameterFrame.orbitEntry (Quotient.out_eq z.2)

end BMSZ.Counting.CartanSp
