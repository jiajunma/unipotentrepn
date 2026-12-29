import CombUnipotent.Howe.VacuumGeneration
import CombUnipotent.Analysis.IntegralFockSchrodinger

/-!
# Canonical coordinates on the vacuum-generated submodule

The basis, the scale of the Fock oscillator and the adapted real
frame are fixed. The comparison preserves the specified vacuum,
all Heisenberg operators and the two complex matrix Lie actions.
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

open Analysis.Symplectic Analysis.Heisenberg Fock.Schrodinger

variable (Z : Model s t α β b)
  (ρ : (W →ₗ[ℂ] V) →ₗ[ℂ] Module.End ℂ X) (v : X)

structure VacuumMap (e : Pol ι ≃ₗ[ℂ] vacuumSpace ρ v) : Prop where
  one : (e 1).val = v
  op : ∀ w p, (e (Z.oscillator.op w p)).val = ρ w (e p).val

theorem vacuum_map_of_embedding (φ : Pol ι →ₗ[ℂ] X) (hi : Function.Injective φ)
    (h1 : φ 1 = v) (h : ∀ w p, φ (Z.oscillator.op w p) = ρ w (φ p)) :
    ∃ e : Pol ι ≃ₗ[ℂ] vacuumSpace ρ v, Z.VacuumMap ρ v e ∧ ∀ p, (e p).val = φ p := by
  let e := (LinearEquiv.ofInjective φ hi).trans (LinearEquiv.ofEq _
    _ (Z.vacuum_range ρ h1 h))
  exact ⟨e,⟨h1,h⟩,fun _ ↦ rfl⟩

variable {Z ρ v} {e d : Pol ι ≃ₗ[ℂ] vacuumSpace ρ v}

theorem VacuumMap.unique (h : Z.VacuumMap ρ v e) (k : Z.VacuumMap ρ v d) : e = d := by
  have eq := Z.vacuum_unique ρ
    (φ := (vacuumSpace ρ v).subtype.comp e.toLinearMap)
    (ψ := (vacuumSpace ρ v).subtype.comp d.toLinearMap) (h.one.trans k.one.symm) h.op k.op
  exact LinearEquiv.ext fun p ↦ Subtype.ext (DFunLike.congr_fun eq p)

theorem VacuumMap.derived (h : Z.VacuumMap ρ v e) (A : Module.End ℂ W) (B : Module.End ℂ V)
    (p : Pol ι) :
    e (Z.oscillator.derived Z.chart.dual A B p) =
      vacuumOperator ρ v (P.howeSpace Q Z.chart.dual) (Fock.lie A B) (e p) := by
  let φ := (vacuumSpace ρ v).subtype.comp e.toLinearMap
  exact Subtype.ext (Oscillator.realize_derived (φ := φ) (R := Z.oscillator)
    (ρ := ρ) h.op Z.chart.dual A B p)

variable (Z) {l : ℕ} (D : Adapted (P.howeSpace Q Z.chart.dual) l)

theorem vacuum_coordinates :
    ∃! e : Pol ι ≃ₗ[ℂ] vacuumSpace (Fock.Schrodinger.op D) (Analysis.Vacuum.vector l),
      Z.VacuumMap (Fock.Schrodinger.op D) (Analysis.Vacuum.vector l) e := by
  obtain ⟨φ,hi,_,h1,h⟩ := embedding D Z.oscillator
    (LinearMap.ker_eq_bot.mpr Z.chart.injective) Z.onto
  obtain ⟨e,he,_⟩ := Z.vacuum_map_of_embedding _ _ φ hi h1 h
  exact ⟨e,he,fun _ k ↦ k.unique he⟩

include Z in
theorem vacuum_dense :
    Dense (vacuumSpace (Fock.Schrodinger.op D) (Analysis.Vacuum.vector l) : Set (Analysis.Model l)) := by
  obtain ⟨φ,_,hd,h1,h⟩ := embedding D Z.oscillator
    (LinearMap.ker_eq_bot.mpr Z.chart.injective) Z.onto
  rw [← Z.vacuum_range (Fock.Schrodinger.op D) h1 h]
  exact hd

end BMSZ.AC.Model
