import CombUnipotent.AC.HomUnits
import CombUnipotent.AC.HomSigns
import CombUnipotent.Howe.WeylPolarizations

/-!
# The matrix actions in the Weyl algebra of Hom

Formula (14) of AH1 holds in the generated algebra itself. Both
homomorphisms use the same Darboux frame and the same CCR representation.
-/

noncomputable section

namespace BMSZ.AC.TypeA

open Module MvPolynomial Howe Howe.JointTest
open Analysis.SectionTen.Moment Fock
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer
open Complex (I)
open scoped Classical

open Theory.Paper.JAMS Theory.Paper.JAMS.Quadratic
attribute [local instance 100] LieRing.ofAssociativeRing

variable {N n : ℕ} {E V : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {H : ClassicalSpace E} (b : Darboux H (Fin N × Fin n))
  {ρ : E →ₗ[ℂ] End ℂ V} (h : Quantization.CCR H ρ)

def zLetter (r : Fin N × Fin n) : (weyl h).algebra := letterIn h (b.e r)
def dLetter (r : Fin N × Fin n) : (weyl h).algebra := letterIn h (b.f r)

theorem z_swap (u v : Fin N × Fin n) :
    zLetter b h u * zLetter b h v = zLetter b h v * zLetter b h u := by
  apply sub_eq_zero.mp
  apply Subtype.ext
  change ρ (b.e u) * ρ (b.e v) - ρ (b.e v) * ρ (b.e u) = 0
  rw [h _ _,b.ee,mul_zero,zero_smul]

theorem d_swap (u v : Fin N × Fin n) :
    dLetter b h u * dLetter b h v = dLetter b h v * dLetter b h u := by
  apply sub_eq_zero.mp
  apply Subtype.ext
  change ρ (b.f u) * ρ (b.f v) - ρ (b.f v) * ρ (b.f u) = 0
  rw [h _ _,b.ff,mul_zero,zero_smul]

theorem dz_shift (u v : Fin N × Fin n) :
    dLetter b h u * zLetter b h v =
      zLetter b h v * dLetter b h u + if u = v then 1 else 0 := by
  rw [add_comm,← sub_eq_iff_eq_add]
  apply Subtype.ext
  change ρ (b.f u) * ρ (b.e v) - ρ (b.e v) * ρ (b.f u) = _
  rw [h _ _,b.fe]
  split_ifs
  · rw [one_smul]; rfl
  · rw [zero_smul]; rfl

/-- The differential on the larger space has the positive half trace. -/
def leftAct : Family.linear.U N →ₐ[ℂ] (weyl h).algebra :=
  unitAction _ ((row_law _ _ (z_swap b h) (d_swap b h) (dz_shift b h)).half n)

/-- The Hom convention uses the contragredient action at the smaller space. -/
def rightAct : Family.linear.U n →ₐ[ℂ] (weyl h).algebra :=
  unitAction _ (((column_law _ _ (z_swap b h) (d_swap b h) (dz_shift b h)).half N).opposite)

theorem left_unit (i j : Fin N) :
    leftAct b h (generator i j) =
      (∑ a, zLetter b h (i,a) * dLetter b h (j,a)) + halfTrace n i j :=
  unitAction_gen _ _ i j

theorem right_unit (a c : Fin n) :
    rightAct b h (generator a c) =
      -((∑ i, zLetter b h (i,c) * dLetter b h (i,a)) + halfTrace N c a) :=
  unitAction_gen _ _ a c

theorem commute_generators (i j : Fin N) (a c : Fin n) :
    Commute (leftAct b h (generator i j)) (rightAct b h (generator a c)) := by
  rw [left_unit,right_unit]
  have Hm := mixed_commute _ _ (z_swap b h) (d_swap b h) (dz_shift b h) i j a c
  have aux {R : Type} [Ring R] {u v x y : R} (e : Commute u v)
      (hx : ∀ r, x*r = r*x) (hy : ∀ r, y*r = r*y) :
      Commute (u+x) (-(v+y)) := by
    apply Commute.neg_right
    exact sub_eq_zero.mp ((Theory.Paper.JAMS.Minimal.bracket_central_add u v x y hx hy).trans
      (sub_eq_zero.mpr e.eq))
  exact aux Hm (halfTrace_central n i j) (halfTrace_central N c a)

theorem commute_actions (x : Family.linear.U N) (y : Family.linear.U n) :
    Commute (leftAct b h x) (rightAct b h y) := by
  refine commute_units _ _ (fun a c ↦ ?_) y
  exact (commute_units (leftAct b h) _
    (fun i j ↦ (commute_generators b h i j a c).symm) x).symm

end BMSZ.AC.TypeA
