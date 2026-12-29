import CombUnipotent.Analysis.NativeRallisCharts

/-!
# Analytic data of a smooth representation and its contragredient

The two compact Sobolev topologies are read in a single inner product space.
Only the compact subgroup must preserve that norm. In particular the two
representations need not be conjugates or irreducible.
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms Analysis.RootDensity
open Analysis.OpenCell.Kernel Analysis.Positive MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {AG UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {Z : Family AG UG RG s xs q} {k : Cases s xs}
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
open Analysis.QuotientDual Analysis.Symplectic
open scoped InnerProductSpace

/-- Compact Hilbert structures and intrinsic growth and regularity tests.
The definition makes no reference to the target or to parabolic induction. -/
structure SmoothPair (A : ClassicalGroup) (π : A.G →* (E →L[ℂ] E))
    (σ : A.G →* (H →L[ℂ] H)) (B : Pairing E H) where
  genuine : Genuine A.native.defining π
  paired : Paired (⇑π) (⇑σ) B
  strong : ∀ x, Continuous fun g ↦ π g x
  dualStrong : ∀ y, Continuous fun g ↦ σ g y
  moderate : RadialGrowth.Uniform (RadialGrowth.weight A.native.coord) π
  dualModerate : RadialGrowth.Uniform (RadialGrowth.weight A.native.coord) σ
  admissible : Admissible A.dk A.native.K.subtype (⇑σ)
  weak : WeakOn (⇑π) {d | Direction d}
  dualWeak : WeakOn (⇑σ) {d | Direction d}
  Q : Type
  [norm : NormedAddCommGroup Q]
  [inner : InnerProductSpace ℂ Q]
  j : E →L[ℂ] Q
  v : H →L⋆[ℂ] Q
  form : ∀ x y, B x y = ⟪v y, j x⟫_ℂ
  injective : Function.Injective j
  dualInjective : Function.Injective v
  dense : DenseRange j
  dualDense : DenseRange v
  isometry : ∀ l x, ‖j (π (A.native.K.subtype l) x)‖ = ‖j x‖
  smooth : SmoothTopology (⇑π ∘ A.native.K.subtype) {d | Direction d} (normA j)
  dualSmooth : SmoothTopology (⇑σ ∘ A.native.K.subtype) {d | Direction d} (normD v)

attribute [instance] SmoothPair.norm SmoothPair.inner

variable {π : AG.G →* (E →L[ℂ] E)} {σ : AG.G →* (H →L[ℂ] H)} {B : Pairing E H}
  (r : SmoothPair AG π σ B)
include r in
theorem SmoothPair.invariant (g : AG.G) (x : E) (y : H) :
    B (π g x) (σ g y) = B x y := by
  rw [r.paired.adjoint]
  change B ((π g⁻¹ * π g) x) y = _
  rw [← map_mul,inv_mul_cancel,map_one]
  rfl

end BMSZ.Theory.GoodIntegral.Directional
