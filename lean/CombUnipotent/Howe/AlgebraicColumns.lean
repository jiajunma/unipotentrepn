import CombUnipotent.Howe.AlgebraicJoint

/-!
# Algebraic column conditions for the first surviving polynomial grade

The span tests involve only the polynomial realization. The two
simultaneous compact operations are required separately on each
Harish-Chandra module. No joint map or quotient enters these data.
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

variable (Z : Model s t α β b)

def BySource (L : Submodule ℂ (Pol ι)) : Prop :=
  (∀ g p, p ∈ L → a g p ∈ L) ∧ (∀ A p, p ∈ L → Z.omega A p ∈ L)

def ByTarget (L : Submodule ℂ (Pol ι)) : Prop :=
  (∀ h p, p ∈ L → b.move h p ∈ L) ∧ (∀ B p, p ∈ L → Z.omegaLeft B p ∈ L)

structure AlgebraicColumn (L : Submodule ℂ (Pol ι)) where
  v : Pol ι
  survives : v ∉ L
  left : End ℂ (Pol ι)
  right : End ℂ (Pol ι)
  left_fixed : left v = v
  right_fixed : right v = v
  byTarget : ∀ W, Z.ByTarget W → L ≤ W → v ∈ W → ∀ p, left p ∈ W
  bySource : ∀ W, Z.BySource W → L ≤ W → v ∈ W → ∀ p, right p ∈ W
  sourceTest : ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (M : HC s X),
    ∃ e : End ℂ X, ∀ p x, (left p,e x) ∈
      Submodule.span ℂ (Set.range fun g ↦ (a g p,M.K g⁻¹ x))
  targetTest : ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] (N : HC t Y),
    ∃ r : End ℂ Y, ∀ p y, (right p,r y) ∈
      Submodule.span ℂ (Set.range fun h ↦ (b.move h p,N.K h y))

def AlgebraicColumns : Prop :=
  ∀ L, Z.BySource L → Z.ByTarget L → L ≠ ⊤ → Nonempty (Z.AlgebraicColumn L)

def AlgebraicHowe : Prop :=
  (∀ (X Y U : Type) [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
      [AddCommGroup U] [Module ℂ U] (M : HC s X) (N : HC t Y) (R : HC s U),
    M.Irreducible → N.Irreducible → R.Irreducible →
    ∀ (f : Z.AlgebraicJoint M N) (g : Z.AlgebraicJoint R N),
      f ≠ 0 → g ≠ 0 → M.Isomorphic R) ∧
  (∀ (X Y U : Type) [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
      [AddCommGroup U] [Module ℂ U] (M : HC s X) (N : HC t Y) (R : HC t U),
    M.Irreducible → N.Irreducible → R.Irreducible →
    ∀ (f : Z.AlgebraicJoint M N) (g : Z.AlgebraicJoint M R),
      f ≠ 0 → g ≠ 0 → ∃ e : Y ≃ₗ[ℂ] U, N.Respects R e.toLinearMap ∧
        ∀ p x, e (f.val p x) = g.val p x) ∧
  (∀ (X Y : Type) [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
      (M : HC s X) (N : HC t Y), M.Irreducible → N.Irreducible →
    ∀ f g : Z.AlgebraicJoint M N, f ≠ 0 → ∃ c : ℂ, g = c • f)

end BMSZ.AC.Model
