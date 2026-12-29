import CombUnipotent.Howe.VacuumAction
import CombUnipotent.Howe.AlgebraicCompact
import CombUnipotent.Analysis.IntegralFockWitness

/-!
# Both compact actions on the actual vacuum space

The comparison uses the values of the whole vacuum characters,
including the action of the deck transformation. It is stated first
on arbitrary compact lifts, before specializing to the given pair.
-/

noncomputable section
namespace BMSZ.AC.Model
open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {Y U Z' : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z'] [Module ℂ Z']

open Analysis Analysis.Symplectic Analysis.Heisenberg Fock.Schrodinger
variable {Z : Model s t α β b}
  {l : ℕ} {D : Adapted (P.howeSpace Q Z.chart.dual) l}
  {e : Pol ι ≃ₗ[ℂ] vacuumSpace (Fock.Schrodinger.op D) (Analysis.Vacuum.vector l)}
  {G' H' K L : Type} [Group G'] [Group H'] [TopologicalSpace G'] [TopologicalSpace H']
  [Group K] [Group L]
  {σ : G' →* P.realGroup} {η : H' →* Q.realGroup}
  {A : Heisenberg.Oscillator (G' × H') l}
  {i : K →* H'} {j : L →* G'} {k : K → G} {τ : L → H}
  (hA : Symplectic.Implements D σ η A)
  (hc : PolynomialActions.CompactAgreement A s t σ η i j k τ)

include hA hc in
theorem VacuumMap.source (h : Z.VacuumMap (Fock.Schrodinger.op D) (Analysis.Vacuum.vector l) e) (z : K) (p : Pol ι) :
    (e (a (k z) p)).val = (A.atPoint (1,i z)).op (e p).val := by
  let φ := (vacuumSpace (Fock.Schrodinger.op D) (Analysis.Vacuum.vector l)).subtype.comp e.toLinearMap
  exact Z.actions.linearize_source (φ := φ) (R := Z.oscillator)
    (LinearMap.ker_eq_bot.mpr Z.chart.injective) Z.onto h.one h.op hA (hc.src z) (hc.src_vac z) p

include hA hc in
theorem VacuumMap.target (h : Z.VacuumMap (Fock.Schrodinger.op D) (Analysis.Vacuum.vector l) e) (z : L) (p : Pol ι) :
    (e (b.move (τ z) p)).val = (A.atPoint (j z,1)).op (e p).val := by
  let φ := (vacuumSpace (Fock.Schrodinger.op D) (Analysis.Vacuum.vector l)).subtype.comp e.toLinearMap
  exact Z.actions.linearize_target (φ := φ) (R := Z.oscillator)
    (LinearMap.ker_eq_bot.mpr Z.chart.injective) Z.onto h.one h.op hA
    (of_pullback α β Z.src) (hc.tgt z) (hc.tgt_vac z) p

include hA hc in
theorem VacuumMap.compact (h : Z.VacuumMap (Fock.Schrodinger.op D) (Analysis.Vacuum.vector l) e) :
    (∀ z : K, ∀ u : vacuumSpace (Fock.Schrodinger.op D) (Analysis.Vacuum.vector l),
      (transferAction e Z.polynomialSource (k z) u).val = (A.atPoint (1,i z)).op u.val) ∧
    ∀ z : L, ∀ u : vacuumSpace (Fock.Schrodinger.op D) (Analysis.Vacuum.vector l),
      (transferAction e Z.polynomialCompact (τ z) u).val = (A.atPoint (j z,1)).op u.val := by
  constructor
  · intro z u
    obtain ⟨p,rfl⟩ := e.surjective u
    rw [transfer_apply]
    exact h.source hA hc z p
  intro z u
  obtain ⟨p,rfl⟩ := e.surjective u
  rw [transfer_apply]
  exact h.target hA hc z p

end BMSZ.AC.Model
