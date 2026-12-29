import CombUnipotent.AC.ReesLaurentSpace
import CombUnipotent.AC.ReesLaurentAction
import CombUnipotent.AC.ReesLaurentCompact
import CombUnipotent.AC.Source

/-! # Layers of the given module cut out by the graded Laurent image
-/

noncomputable section
namespace BMSZ.AC.Rees
open BMSZ Module BMSZ.Analysis.SectionTen.Moment
open scoped Classical
open ClassicalSpace ClassicalSpace.PolarOrbit OrbitFibre.Regular

variable {V X G : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
    [Group G] [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {s : Cover G Q} (M : HC s X)
    (J : Submodule ℂ (ℤ → X)) (b : ℤ)
    (ht : ∀ z ∈ J, (fun i : ℤ ↦ z (i-1)) ∈ J)
    (hb : ∀ z ∈ J, ∀ i ≤ b, z i = 0)
    (hd : ∀ a : Q.g, ∀ z ∈ J, (fun i : ℤ ↦ M.D a (z (i-1))) ∈ J)

omit [FiniteDimensional ℂ V] in
include hd in
theorem laurent_step (a : Q.g) (n : ℕ) (x : X) (hx : x ∈ laurentSpace J (n+b)) :
    M.D a x ∈ laurentSpace J ((↑(n+1 : ℕ) : ℤ)+b) := by
  rw [show ((↑(n+1 : ℕ) : ℤ)+b) = n+b+1 by omega]
  exact laurent_operator J (M.D a) (hd a) _ x hx

/-- The cutoff may be any strict lower bound for degrees in the image. -/
def laurentLayers : Layers V X where
  space n := laurentSpace J (n+b)
  start := by simpa using laurent_start J b hb
  mono := monotone_nat_of_le_succ fun n x hx ↦ by
    rw [show ((↑(n+1 : ℕ) : ℤ)+b) = n+b+1 by omega]
    exact laurent_raise J ht _ x hx
  act a := M.D (HC.direction Q a)
  step a := laurent_step M J b hd _
  bracket a c n x hx := by
    have h := laurent_step M J b hd (bracket (HC.direction Q a) (HC.direction Q c)) n x hx
    rw [M.lie] at h
    exact h

end BMSZ.AC.Rees
