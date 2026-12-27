import CombUnipotent.Analysis.IntegralFockDualReverse

/-! # The Weyl formulas from finite-dimensional real path systems -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
open Module Finset Symplectic Heisenberg Real
open scoped Classical InnerProductSpace
open Complex (I)

variable {l : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] {C : ClassicalSpace E}

open ClassicalSpace

variable {V W G H : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {hd : P.IsHoweDual Q}
  {D : Adapted (P.howeSpace Q hd) l}
  {σ : G →* P.realGroup} {η : H →* Q.realGroup}
  {Ω : Heisenberg.Oscillator (G × H) l}
  {γ : ℝ → G} {δ : ℝ → H}
  (hA : Symplectic.Implements D σ η Ω)

/-- A family of genuine one-parameter subgroups giving the trace coordinates
of the noncompact Lie subspace, with a lift of the Cartan element. -/
structure Axes [FiniteDimensional ℂ E] {I : Type*} [Fintype I]
    (pr : G →* C.realGroup) (Y : Paths E G I) where
  axis : ∀ i, Axis pr (Y.line i)
  spans : ∀ a, ∑ i, Y.coeff a i • (axis i).Z.val = (traceDirection C a).val
  flip : ∃ k, (pr k).val.toLinearMap = C.L

variable [IsTopologicalGroup G] [IsTopologicalGroup H] [T1Space G] [T1Space H]
  [Finite σ.ker] [Finite η.ker]
  {ι I J : Type*} [Fintype ι] [Fintype I] [Fintype J]
  {Y : Paths V H I} {X : Paths W G J} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}

def WeylAlong.source_axes (R : Fock.Oscillator P Q β)
    (hi : LinearMap.ker β = ⊥) (ho : LinearMap.range β = P.polarization Q)
    (hA : Symplectic.Implements D σ η Ω) (A : Axes η Y) :
    WeylAlong D Y (Symplectic.source Ω) (fun u ↦ lie 0 (traceDirection Q u).val) where
  zero i := (A.axis i).zero
  add i := (A.axis i).add
  tangent i := pushSource W (A.axis i).Z.val
  reads a := by rw [← pushSource_eq,← A.spans,map_sum]; simp only [map_smul]
  test i u L := (sourceReflection hA (A.axis i) A.flip.choose_spec).test R hi ho u L

def WeylAlong.target_axes (R : Fock.Oscillator P Q β)
    (hi : LinearMap.ker β = ⊥) (ho : LinearMap.range β = P.polarization Q)
    (hA : Symplectic.Implements D σ η Ω) (A : Axes σ X) :
    WeylAlong D X (Symplectic.target Ω).act (fun u ↦ lie (traceDirection P u).val 0) where
  zero i := (A.axis i).zero
  add i := (A.axis i).add
  tangent i := pushTarget V (A.axis i).Z.val
  reads a := by rw [← pushTarget_eq,← A.spans,map_sum]; simp only [map_smul]
  test i u L := (targetReflection hA (A.axis i) A.flip.choose_spec).test R hi ho u L

end BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
