import CombUnipotent.Howe.AlgebraicSource
import CombUnipotent.Howe.AlgebraicTarget

/-!
# Algebraic local duality from the first surviving columns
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

theorem howe_of_columns (h : Z.AlgebraicColumns) : Z.AlgebraicHowe := by
  refine ⟨?_,?_,?_⟩
  · intro X Y U _ _ _ _ _ _ M N R hm hn hr f g
    exact f.source_iso g h hm hn hr
  · intro X Y U _ _ _ _ _ _ M N R hm hn hr f g
    exact f.target_iso g h hm hn hr
  intro X Y _ _ _ _ M N hm hn f g
  exact f.proportional g h hm hn

end BMSZ.AC.Model
