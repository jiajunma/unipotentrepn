import CombUnipotent.Howe.CenterArc

/-!
# One determinant test for the full action on the center

The auxiliary positive grading has no negative part. The Cayley
calculation reduces the action on the center to at most two values,
and gives the identity for the alternating form.
-/

noncomputable section
namespace BMSZ.Howe.CenterIndex
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open BMSZ.AC BMSZ.AC.Isometry BMSZ.Theory
open scoped Classical Topology
open Filter Graded Symbols UniversalEnvelopingAlgebra
attribute [local instance 2000] LieRing.ofAssociativeRing
variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}

theorem positive_grading (Q : ClassicalSpace V) (x : V) : (positive Q).S x = x := by
  rw [S_apply]
  change (phase 1)⁻¹ • x = _
  simp [phase]

variable [FiniteDimensional ℂ V]

def orientation (g : Q.isometryGroup) := gradeDet (positive Q) g.val 1

theorem negative_empty (g : Q.isometryGroup) :
    gradeDet (positive Q) g.val (-1) = 1 := by
  apply detOn_id
  intro x hx
  rw [Module.End.mem_eigenspace_iff,positive_grading,neg_one_smul] at hx
  have h₀ : (2:ℂ) • x = 0 := (two_smul ℂ x).trans (eq_neg_iff_add_eq_zero.mp hx)
  have he : x = 0 := (smul_eq_zero.mp h₀).resolve_left two_ne_zero
  rw [he,map_zero]

theorem orientation_mul (g h : Q.isometryGroup) :
    orientation (g*h) = orientation g * orientation h :=
  Characters.detOn_mul (Levi.grade_stable (complete g) 1) (Levi.grade_stable (complete h) 1)

theorem orientation_sign (g : Q.isometryGroup) :
    orientation g = 1 ∨ orientation g = -1 :=
  sq_eq_one_iff.mp (sign_square (C := positive Q) rfl (complete g) (Or.inl rfl))

theorem even_center (g : Q.isometryGroup)
    (hg : Q.ε = 1 → orientation g = 1) (x : Subalgebra.center ℂ (algebra Q)) :
    twist g x.val = x.val := by
  have he : centralAction Q (complete g) = 1 := by
    apply (cayley_center Q).trivial
    rintro _ hε _ (rfl|rfl)
    · exact hg hε
    exact negative_empty g
  have hx := congrArg (fun a : Equiv.Perm (Subalgebra.center ℂ (algebra Q)) ↦ a x) he
  exact congrArg Subtype.val hx

theorem generated_center {h : Q.isometryGroup} (hh : orientation h = -1)
    (x : Subalgebra.center ℂ (algebra Q)) (hx : twist h x.val = x.val)
    (g : Q.isometryGroup) : twist g x.val = x.val := by
  rcases orientation_sign g with hg|hg
  · exact even_center g (fun _ ↦ hg) x
  have he : orientation (g*h) = 1 := by rw [orientation_mul,hg,hh];norm_num
  have hw := even_center (g*h) (fun _ ↦ he) x
  rwa [twist_mul,hx] at hw

end BMSZ.Howe.CenterIndex
