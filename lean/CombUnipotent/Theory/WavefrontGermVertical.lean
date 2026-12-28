import CombUnipotent.Theory.WavefrontGermDecay

/-! # Real dilations of the nilradical and the Haar Jacobian -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}
  {zs : DualPart} {L G : Type} [Group L] [Group G]

def act (x : Chart V) (v : Vertical C P) : Chart V :=
  chart (v.k.val.conj (chart.symm x + v.R))

def dilate (r : ℝ) (v : Vertical C P) : Vertical C P where
  k := v.k
  R := (r : ℂ) • v.R
  strict := (Levi.strict C P).smul_mem _ v.strict
  real := by
    intro x
    simp only [LinearMap.smul_apply,map_smulₛₗ,Complex.conj_ofReal,v.real x]

theorem act_smul (t : ℝ) (x : Chart V) (v : Vertical C P) :
    t • act x v = act (t • x) (dilate t v) := by
  simp only [act,dilate,← Complex.coe_smul, map_smul,← smul_add]

def weight (d : ℕ) (v : Vertical C P) : ℝ :=
  ((1 + ‖chart v.R‖) ^ d)⁻¹

/-- Haar properties used on the product of the compact group and the
real nilradical. The scaling degree is its real additive dimension. -/
structure Haar (ν : Measure (Vertical C P)) (b : ℕ) : Prop where
  measurable : ∀ x : Chart V, Measurable fun v : Vertical C P ↦ act x v
  decay : ∃ d : ℕ, Integrable (weight d) ν
  proper : ∀ x : Chart V, ∃ A : ℝ, 0 ≤ A ∧
    ∀ v : Vertical C P, 1 + ‖chart v.R‖ ≤ A * (1 + ‖act x v‖)
  scale : ∀ t : ℝ, 0 < t → ∀ f : Vertical C P → ℂ,
    (∫ v, f (dilate t⁻¹ v) ∂ν) = (t : ℂ)^b * ∫ v, f v ∂ν

end BMSZ.Theory.WavefrontRow.Incidence.Germs
