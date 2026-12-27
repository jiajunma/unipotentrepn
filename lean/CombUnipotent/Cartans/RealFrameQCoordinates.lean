import CombUnipotent.Cartans.RealParameterQActual
import CombUnipotent.Cartans.RealMatrixQOrientation
import CombUnipotent.Specht.RenameLabel

/-! # Moving all quaternionic charts to the matrix coordinates -/

noncomputable section

namespace BMSZ.Counting.CartanQ.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open CartanB RealTorus Sum
variable {t s r : ℕ} {B G : Type}

open RealMatrix Standard
open CartanB.Langlands.Chamber (Plane)
variable {T K : Type} (a : T ≃ Fin t) (b : K ≃ Plane s r)

def pad : Axis T K ≃ I t s r :=
  (Equiv.sumCongr (doubleMap a) (Equiv.refl _)).trans (Q.pad _ b)

def turn (t s r : ℕ) : SignedPerm (I t s r) := Roots.blocks (alternate (Fin t),1)

def chart : SignedPerm (Axis T K) ≃ SignedPerm (I t s r) :=
  (signedCongr (pad a b)).toEquiv.trans (Equiv.mulLeft (turn t s r))

variable (e : B ⊕ G ≃ Axis T K) (v : SignedPerm (Axis T K))

theorem chart_apply : chart a b v = turn t s r * rename (pad a b) v := rfl

theorem chart_letter (i : Axis T K) :
    (chart a b v).π (pad a b i) = pad a b (v.π i) := by
  rw [chart_apply,mul_perm,Perm.mul_apply,rename_perm]
  cases v.π i <;> rfl

theorem residue_eq (i : Axis T K) :
    residue (e.trans (pad a b)) (chart a b v) (pad a b i) = colors e v i := by
  obtain ⟨j,rfl⟩ := v.π.surjective i
  rw [← chart_letter,residue,symm_apply_apply,colors_image]
  change (e.symm ((pad a b).symm (pad a b j))).isRight = _
  rw [symm_apply_apply]
  rfl

theorem pair_color (i : T) (z : Bool) :
    residue (e.trans (pad a b)) (chart a b v) (inl (a i,z)) = colors e v (inl (i,z)) :=
  residue_eq a b e v (inl (i,z))

theorem admissible_iff (axial : Bool) (d : Roots t s r) :
    RealTorus.Periodic (baseWeight axial (e.trans (pad a b)) d (chart a b v)) ↔
      Good (colors e v) := by
  rw [admissible,Directions.Colors,Good,a.surjective.forall,b.surjective.forall]
  simp only [pair_color]
  exact and_congr_right fun _ ↦ forall_congr' fun j ↦ by
    rw [show inr (inl (b j)) = pad a b (inr j) from rfl,residue_eq]

theorem chart_block (u : CartanSp.Cross B G) :
    chart a b (v * block e u) = chart a b v * block (e.trans (pad a b)) u := by
  rw [chart_apply,chart_apply,map_mul,mul_assoc]
  rfl

end BMSZ.Counting.CartanQ.Langlands
