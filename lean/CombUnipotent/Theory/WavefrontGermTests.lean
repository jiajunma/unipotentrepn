import CombUnipotent.Theory.WavefrontGermTail

/-! # Local exponential tests of a specified Harish-Chandra character space -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}
  {zs : DualPart} {L G : Type} [Group L] [Group G]

def exponential (x : Chart V) (g : V ≃ₗ[ℂ] V) : Prop :=
  let := Euclidean.topology V
  ∀ v : V, HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) •
    ((chart.symm x)^n) v) (g v)

/-- The compactly supported amplitude includes the square root
Jacobian and a cutoff identically one near the identity. -/
structure Tests (C : ClassicalSpace V) (X : CharacterSpace G) where
  matrix : G →* C.realGroup
  log : G → Chart V
  amp : G → ℂ
  identity : log 1 = 0
  unit : amp 1 ≠ 0
  real : ∀ g, RealElement C (chart.symm (log g))
  exp : ∀ g, amp g ≠ 0 → exponential (log g) (matrix g).val
  mem : ∀ (φ : SchwartzMap (Chart V) ℂ) (t : ℝ),
    (fun g ↦ amp g * φ (t⁻¹ • log g)) ∈ X.test

def Tests.test {X : CharacterSpace G} (A : Tests C X) (φ : SchwartzMap (Chart V) ℂ)
    (t : ℝ) : X.test := ⟨_,A.mem φ t⟩

def slice (ν : Measure (Vertical C P)) (φ : SchwartzMap (Chart V) ℂ)
    (x : Chart V) : ℂ := ∫ v, φ (act x v) ∂ν

variable {ν : Measure (Vertical C P)} {b : ℕ}

theorem Haar.scaled (H : Haar ν b) (φ : SchwartzMap (Chart V) ℂ) (x : Chart V)
    {t : ℝ} (ht : 0 < t) :
    (∫ v, φ (t⁻¹ • act x v) ∂ν) = (t : ℂ)^b * slice ν φ (t⁻¹ • x) := by
  simp only [act_smul]
  exact H.scale t ht (fun v ↦ φ (act (t⁻¹ • x) v))

end BMSZ.Theory.WavefrontRow.Incidence.Germs
