import CombUnipotent.Theory.SiegelLengthSingle

/-! # Products of one or two scalar principal series -/

noncomputable section

namespace BMSZ.Theory.SiegelLength
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelFrobenius
attribute [local instance] model_poly polynormable_quotient first_quotient full_smul full_t2
  dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} (P : F.SiegelFactors)
open SiegelSeed Diagonal.Forms
open SiegelResidual
variable (i j : Characters s)

abbrev includeAt : (P.series j).X →L[ℂ] Space P :=
  ContinuousLinearMap.single ℂ (fun r ↦ (P.series r).X) j

abbrev project : Space P →L[ℂ] (P.series j).X := ContinuousLinearMap.proj j

theorem include_action (g : R.G) (v : (P.series j).X) :
    includeAt P j ((P.series j).τ g v) = act P g (includeAt P j v) := by
  funext r
  change Pi.single (M := fun r ↦ (P.series r).X) j _ r = (P.series r).τ g
    (Pi.single (M := fun r ↦ (P.series r).X) j v r)
  by_cases e : r = j
  · subst r
    rw [Pi.single_eq_same,Pi.single_eq_same]
  rw [Pi.single_eq_of_ne e,Pi.single_eq_of_ne e,map_zero]

theorem left_inverse : Function.LeftInverse (project P j) (includeAt P j) :=
  fun _ ↦ Pi.single_eq_same _ _

theorem include_surject (hu : ∀ l, l = i ∨ l = j) (x : Space P) (h : project P i x = 0) :
    ∃ z, includeAt P j z = x := by
  refine ⟨x j,?_⟩
  funext l
  change Pi.single (M := fun r ↦ (P.series r).X) j (x j) l = x l
  by_cases e : l = j
  · subst l
    rw [Pi.single_eq_same]
  rw [Pi.single_eq_of_ne e,(hu l).resolve_right e]
  exact h.symm

theorem two (hs : s = .B ∨ s = .D) (hne : i ≠ j)
    (h : Images (act P) (project P i)) {a b : ℕ}
    (hi : AtMost (P.series i).τ a) (hj : AtMost (P.series j).τ b) :
    AtMost (act P) (a+b) := by
  have hu (l : Characters s) : l = i ∨ l = j := by
    have p := i.isLt
    have q := j.isLt
    have r := l.isLt
    simp only [ite_eq_left hs] at p q r
    have e : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
    exact (show l.val = i.val ∨ l.val = j.val by omega).imp Fin.ext Fin.ext
  exact add h (fun _ _ ↦ rfl) (include_action P j) (include_surject P i j hu)
    (left_inverse P j).injective (left_inverse P i).surjective hi hj

theorem one (hs : ¬(s = .B ∨ s = .D)) {b : ℕ} (hj : AtMost (P.series j).τ b) :
    AtMost (act P) b := by
  refine single (include_action P j) ⟨(left_inverse P j).injective,fun x ↦ ⟨x j,?_⟩⟩ hj
  funext l
  have e : l = j := by
    have p := l.isLt
    have q := j.isLt
    simp only [ite_eq_right hs] at p q
    exact Fin.ext (by omega)
  subst l
  exact Pi.single_eq_same _ _

end BMSZ.Theory.SiegelLength
