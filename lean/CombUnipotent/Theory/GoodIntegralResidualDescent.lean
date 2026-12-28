import CombUnipotent.Theory.GoodIntegralResidualIncoming
import CombUnipotent.Theory.GoodIntegralResidualClosure
import CombUnipotent.Theory.GoodIntegralResidualQuotient

/-! # Descent of the lower action to the closed quotient -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Residual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

open SquareRoot FullBound

open ClassicalGroup StarExact StarExact.IntegralTests CompletedTensor Symplectic.Two
open Heisenberg.TensorIdentification
attribute [local instance] StarExact.full_smul
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : ClassicalGroup.Family A U R s xs q}
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [FirstCountableTopology X]
  {π : A.G →* (X →L[ℂ] X)} {L : Sections R} {Y : Sections U}

variable {I : Type} [Fintype I] {H : I → Type} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    {l m n : I → ℕ}
    {B : ∀ i, Oscillator (H i × A.G) (l i)} {C : ∀ i, Oscillator (U.G × H i) (m i)}
    {O : ∀ i, Oscillator (R.G × H i) (n i)}
    {P Q : Type} [AddCommGroup P] [Module ℂ P] [TopologicalSpace P]
    [AddCommGroup Q] [Module ℂ Q] [TopologicalSpace Q]
    {f : P →L[ℂ] L.X} {p : L.X →L[ℂ] (∀ i, Full (Symplectic.source (O i)))}
    {t : U.G → Q →L[ℂ] Q}

set_option maxHeartbeats 530000 in
/-- Pass from the middle term to the quotient by the closure of the
incoming image using the tensor kernel identity and right exactness. -/
theorem descend
    (hs : ∀ i, ∃ V, Splits V (O i) (B i) (C i) F.j F.ι)
    (hp : Function.Surjective p) (ho : IsOpenMap p) (hk : p.ker = f.range)
    (he : ∀ g z, p (L.τ g z) = fullBlock O g (p z))
    (q₀ : CompletedTensor X L.X →L[ℂ] Y.X)
    (hq : Function.Surjective q₀) (oq : IsOpenMap q₀)
    (hA : ∀ g z, q₀ (StarExact.diagonal π (L.τ ∘ F.j) g z) = q₀ z)
    (hU : Tracks q₀ (L.τ ∘ F.ι) Y.τ)
    (j : Q →L[ℂ] Y.X)
    (hj : ∀ g x, j (t g x) = Y.τ g (j x))
    (hm : ∀ z, q₀ (CompletedTensor.map (ContinuousLinearMap.id ℂ X) f z) ∈ Set.range j) :
    ∃ b : (∀ i, iteratedFull π (B i) (C i)) →L[ℂ] Cokernel (inclusion j),
      Function.Surjective b ∧ ∀ g z, b (piAct (fun i ↦ ⇑(full (C i) (full (B i) π))) g z) =
        cokAction (tracks j hj) g (b z) := by
  let w := (q₀.comp (CompletedTensor.map (ContinuousLinearMap.id ℂ X) f)).codRestrict
    j.range.topologicalClosure (fun z ↦ subset_closure (hm z))
  have hd (z) : inclusion j (w z) = q₀ (CompletedTensor.map (ContinuousLinearMap.id ℂ X) f z) :=
    rfl
  obtain ⟨M,hM,_,hL⟩ := cokernel_descends (l := p) (p := w) (q := q₀) (d := inclusion j)
    (π := ⇑π) (b := L.τ ∘ F.j)
    (ρ := fullBlock O ∘ F.j) hp ho hk (inclusion_closed j) hq oq hd hA (fun g ↦ he (F.j g))
  have hh := cokernel_equivariant_of_descent (l := p) (π := ⇑π) (s' := L.τ ∘ F.ι) (ρ := fullBlock O ∘ F.j)
    (τ := fullBlock O ∘ F.ι) hp (tracks j hj) (fun g ↦ he (F.ι g))
    (block_commutes hs) (inclusion_closed j) hU M hL
  obtain ⟨e,he'⟩ := smaller_full π hs
  refine ⟨M.comp e.symm.toContinuousLinearMap,hM.comp e.symm.surjective,fun g z ↦ ?_⟩
  obtain ⟨z,rfl⟩ := e.surjective z
  rw [← he' g z]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
  exact hh g z

end BMSZ.Theory.GoodIntegral.Residual
