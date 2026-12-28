import CombUnipotent.Theory.WavefrontGermTests

/-! # The local Haar change of variables independent of any character -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}
  {zs : DualPart} {L G : Type} [Group L] [Group G]

/-- Lie algebra of the actual block diagonal Levi. -/
def Block (hp : Isotropic C P) (x : Chart V) : Prop :=
  RealElement C (chart.symm x) ∧
    ∃ A Y, chart.symm x = hp.diagonal A Y

/-- The elementary exponential change of variables is stated on
ordinary functions, before either representation has been chosen. -/
structure Coordinates (hp : Isotropic C P) (ν : Measure (Vertical C P))
    (p : CharacterSpace.Parabolic L G) (A : Tests C p.source) (B : Tests C p.target) where
  matrix : A.matrix = B.matrix.comp p.embed
  block : ∀ l (t : ℝ), Block hp (t • A.log l)
  J : L → ℂ
  c : Chart V → ℂ
  d : L → ℂ
  source : ∀ l, A.amp l = J l * d l
  bounded : ∃ K : ℝ, 0 ≤ K ∧ ∀ l, ‖J l‖ ≤ K
  measurable : Measurable c
  left : ∀ z, ‖c z‖ ≤ 1
  right : ∀ l, ‖d l‖ ≤ 1
  near : ∃ δ : ℝ, 0 < δ ∧ ∀ l, J l ≠ 0 → ∀ v : Vertical C P,
    ‖act (A.log l) v‖ < δ → c (act (A.log l) v) = d l
  projection : ∃ D : ℝ, 0 ≤ D ∧ ∀ l (v : Vertical C P),
    ‖chart v.R‖ ≤ D * ‖act (A.log l) v‖
  jacobian : ∀ F : Chart V → ℂ, Continuous F → ∀ l,
    (Real.sqrt (p.modulus l) : ℂ) *
      (∫ k : p.K, ∫ n : p.N,
        let g := k.val⁻¹ * p.embed l * n.val * k.val
        B.amp g * F (B.log g) ∂p.dn ∂p.dk) =
      J l * ∫ v, c (act (A.log l) v) * F (act (A.log l) v) ∂ν

end BMSZ.Theory.WavefrontRow.Incidence.Germs
