import CombUnipotent.Theory.SiegelVacuumEndpoint

/-! # The same bilinear form and kernel in the reverse order of (7.7) -/

noncomputable section

namespace BMSZ.Theory.SiegelVacuum
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Analysis.Symplectic Analysis.Heisenberg Analysis.Positive
open MeasureTheory RootDensity QuotientDual ActualMargins Symplectic.Two
open Real (exp exp_pos)

variable {S A U R : ClassicalGroup} {l m n : ℕ}
  (d : ClassicalGroup.Diagram S A U R l m n) {k κ : ℕ}
  (h : Appears S.sig A.sig U.sig k κ)

open Heisenberg.TensorIdentification
attribute [local instance] model_poly CompletedTensor.polynormable polynormable_quotient

variable {X : Product l m ≃L[ℂ] Model n}
  {P : Pairing (Product l m) (Product l m)}
  (T : Ambient (move X d.ambient d.j) P S.dg)

include T in
theorem same_form (x y : Product l m) :
    P x y = average d h (X x) (dual X y) := by
  rw [formula,← Rallis.formula d.ambient T,ContinuousLinearEquiv.symm_apply_apply]

include T in
theorem same_kernel (x : Model n) :
    Rallis.projection P X x = 0 ↔ x ∈ (average d h).ker := by
  refine (Submodule.Quotient.mk_eq_zero P.ker).trans ?_
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  change P (X.symm x) = 0 ↔ average d h x = 0
  constructor
  · intro hx
    apply LinearMap.ext
    intro z
    obtain ⟨y,rfl⟩ := (dual X).surjective z
    have he := same_form d h T (X.symm x) y
    rw [ContinuousLinearEquiv.apply_symm_apply,hx,LinearMap.zero_apply] at he
    exact he.symm
  · intro hx
    apply LinearMap.ext
    intro y
    rw [same_form d h T,ContinuousLinearEquiv.apply_symm_apply,hx,LinearMap.zero_apply,
      LinearMap.zero_apply]

include T h in
theorem reverse_nonzero (ph : d.Phases) :
    Rallis.projection P X (vector n) ≠ 0 :=
  fun he ↦ detects d h ph ((same_kernel d h T _).mp he)

include T h in
theorem reverse_relations (ph : d.Phases) (hi : Positive.Irreducible (trivialFull d.ambient)) :
    (Rallis.projection P X).ker = relations (Symplectic.source d.ambient) := by
  rw [← kernel d h ph hi]
  exact Submodule.ext (same_kernel d h T)

end BMSZ.Theory.SiegelVacuum
