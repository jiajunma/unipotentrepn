import CombUnipotent.Theory.JAMSCharacter
import CombUnipotent.Unitary.Infinitesimal
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn

/-! # The sorted single string and the augmentation on the Verma relations -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.TrivialWeight
open BMSZ.Theory BMSZ.Theory.Paper.JAMS BMSZ.Orbit
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem parameter_one_row {n : ℕ} {xs : DualPart} (hs : xs.sum = n) (hl : xs.length ≤ 1) :
    UnitaryLift.parameter xs = UnitaryLift.row n := by
  cases xs with
  | nil =>
      have hn : n = 0 := by simpa using hs.symm
      subst n
      simp [UnitaryLift.parameter, UnitaryLift.row]
  | cons a tl =>
      have htl : tl = [] := by
        cases tl with
        | nil => rfl
        | cons b tl =>
            simp only [List.length_cons] at hl
            omega
      subst tl
      have ha : a = n := by simpa using hs
      subst a
      simp [UnitaryLift.parameter]

theorem action_of_zero_lie {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (d : Family.linear.U n →ₐ[ℂ] Module.End ℂ V)
    (hd : ∀ x : Family.linear.Lie n, d (ι ℂ x) = 0) (ε : Family.linear.U n →ₐ[ℂ] ℂ)
    (he : ∀ x : Family.linear.Lie n, ε (ι ℂ x) = 0) :
    d = (Algebra.ofId ℂ (Module.End ℂ V)).comp ε := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro x
  change d (ι ℂ x) = (Algebra.ofId ℂ (Module.End ℂ V)) (ε (ι ℂ x))
  rw [hd x, he x, map_zero]

end BMSZ.Theory.Paper.JAMS.TrivialWeight
