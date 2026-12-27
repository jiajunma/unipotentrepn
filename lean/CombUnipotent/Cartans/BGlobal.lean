import CombUnipotent.Cartans.BList

/-! # All type B cross orbits at a fixed dual orbit and real form -/

noncomputable section

namespace BMSZ.Counting.CartanB
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical

open Cartans Orbit Symbols

variable {xs : DualPart} {p q : ℕ}

/-- The Cartan coordinates with the compact dimensions fixed by the real form. -/
abbrev Cartan.axes (x : Cartan p q) :=
  Axes (Fin x.t) (Fin x.a) (Fin (compact p q x).s) (Fin (compact p q x).r)

theorem Cartan.card_axes (x : Cartan p q) {n : ℕ} (hn : p+q = 2*n+1) :
    Fintype.card x.axes = n := by
  have he := (label_iff (compact p q x) hn).1
  change 2*x.t + x.a + (compact p q x).r + (compact p q x).s = n at he
  simp only [Cartan.axes,Axes,Doubled,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool]
  omega

/-- The two components already used to define the integral Weyl group. -/
abbrev Coordinates (xs : DualPart) := (Bpart xs .B).I ⊕ (Gpart xs .B).I

def coordinateOrder (h : DualOrbit xs (root .B)) (hz : Form xs .B (p,q)) (x : Cartan p q) :
    Coordinates xs ≃ x.axes :=
  Fintype.equivOfCardEq (by
    rw [Cartan.card_axes x (total_rank h hz),Fintype.card_sum]
    change (Bpart xs .B).S.rank + _ = _
    rw [rank_bad_part h]
    rfl)

/-- The doubly quotiented parameters, before choosing one representative. -/
abbrev AllOrbits {xs : DualPart} {p q : ℕ}
    (e : ∀ x : Cartan p q, Coordinates xs ≃ x.axes) :=
  Σ x, MulAction.orbitRel.Quotient (IntegralWeyl (Bpart xs .B).I (Gpart xs .B).I)
    (CrossPoint (e x))

def allParameters (h : DualOrbit xs (root .B))
    (e : ∀ x : Cartan p q, Coordinates xs ≃ x.axes) :
    AllOrbits e ≃ Parameter p q (nb xs .B) :=
  (sigmaCongrRight fun x ↦ (Frame.reduction (e x)).trans
    (Equiv.cast (show _ = x.Orbits (nb xs .B) from by
      have he : Fintype.card (Bpart xs .B).I = nb xs .B := rank_bad_part h
      rw [he]))).trans (parameters p q _)

/-- No nonempty spaces over an excluded signature. -/
theorem excluded (h : DualOrbit xs (root .B))
    (e : ∀ x : Cartan p q, Coordinates xs ≃ x.axes) (hf : ¬ Fits xs .B (p,q)) :
    IsEmpty (AllOrbits e) :=
  ⟨fun x ↦ hf (feasible (allParameters h e x))⟩

/-- Every nonempty row of the original table occurs once in Theorem 4.5. -/
def crossList (h : DualOrbit xs (root .B)) (hz : Form xs .B (p,q)) (hf : Fits xs .B (p,q))
    (i : Branch) (e : ∀ x : Cartan p q, Coordinates xs ≃ x.axes := coordinateOrder h hz) :
    AllOrbits e ≃ Live h i (p - nb xs .B) (q - nb xs .B) :=
  (allParameters h e).trans (listParameters h i hz hf)

end BMSZ.Counting.CartanB
