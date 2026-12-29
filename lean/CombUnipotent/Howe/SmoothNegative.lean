import CombUnipotent.Howe.SmoothSigns

/-!
# The negative-block sign in (3.16)

The compact formula takes the determinant of the action on the negative
summand. The continuous quadratic character on the group is uniquely
specified by this formula, also when either summand vanishes.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind)
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots

open OrthogonalSum ClassicalSpace.PolarOrbit.Characters

variable (S : ClassicalGroup)

def orthogonal : Prop := S.sig.kind = .B ∨ S.sig.kind = .D

def negativeDet (g : S.G) : ℂ :=
  LinearMap.det (negative S.space (S.native.defining.data.rep g))

theorem continuous_negative : Continuous (negativeDet S) := by
  let L := LinearMap.toMatrix S.space.polarBasis S.space.polarBasis
  have h (g) : negativeDet S g =
      (L (plus S.space) + S.matrix.matrix (S.native.cover.proj g) * L (minus S.space)).det := by
    unfold negativeDet OrthogonalSum.negative
    rw [← LinearMap.det_toMatrix S.space.polarBasis,map_add,
      LinearMap.toMatrix_comp S.space.polarBasis S.space.polarBasis S.space.polarBasis]
    rfl
  have hm := S.native.native.continuous.comp S.native.cover.cont
  rw [show negativeDet S = _ from funext h]
  exact (continuous_const.add (hm.mul continuous_const)).matrix_det

theorem negative_square (h : orthogonal S) (k : S.native.K) :
    negativeDet S k * negativeDet S k = 1 := by
  have hd : S.space.d = 1 := by
    rw [S.native.matched.d,Analysis.Polar.Lie.grading]
    rcases h with h|h <;> rw [h]
  have hk : (S.native.defining.data.rep k).val ∈ S.space.compactGroup := k.prop
  rw [negativeDet,← factor_grade _ hk,ClassicalSpace.PolarOrbit.Characters.factor,pow_zero,pow_one,one_mul]
  exact grade_square hd ⟨hk.1.1,hk.2⟩ (.inr rfl)

theorem negative_product (k l : S.native.K) :
    negativeDet S (k.val*l.val) = negativeDet S k * negativeDet S l := by
  change LinearMap.det (OrthogonalSum.negative S.space
    (S.matrix.rep (S.native.cover.proj (k.val*l.val)))) = _
  rw [map_mul,map_mul,GoodParameter.negative_mul _ (S.matrix.rep (S.native.cover.proj l.val))
    l.prop,map_mul]
  rfl

variable {S}
theorem char_ext {χ ψ : UnitaryCharacter S.G} (h : ∀ g, χ.val g = ψ.val g) : χ = ψ := by
  cases χ
  cases ψ
  congr 1
  exact MonoidHom.ext h

theorem negative_character (d : S.CoverData) (h : orthogonal S) :
    ∃! χ : UnitaryCharacter S.G, (∀ x, χ.val x * χ.val x = 1) ∧
      ∀ k : S.native.K, χ.val k = negativeDet S k := by
  obtain ⟨χ,hχ,eχ⟩ := compact_sign d (negativeDet S)
    ((continuous_negative S).comp continuous_subtypeVal) (negative_product S) (negative_square S h)
  refine ⟨χ,⟨hχ,eχ⟩,fun ψ ⟨hψ,eψ⟩ ↦ char_ext ?_⟩
  exact signs_agree d ψ.cont χ.cont hψ hχ (fun k ↦ (eψ k).trans (eχ k).symm)

def negativeSign (d : S.CoverData) : UnitaryCharacter S.G :=
  if h : orthogonal S then (negative_character d h).exists.choose
  else UnitaryCharacter.trivial _

theorem negativeSign_square (d : S.CoverData) (g : S.G) :
    (negativeSign d).val g * (negativeSign d).val g = 1 := by
  unfold negativeSign
  split
  next h => exact (negative_character d h).exists.choose_spec.1 g
  next => exact one_mul _

theorem negativeSign_compact (d : S.CoverData) (h : orthogonal S) (k : S.native.K) :
    (negativeSign d).val k = negativeDet S k := by
  rw [negativeSign,dite_eq_left h]
  exact (negative_character d h).exists.choose_spec.2 k

theorem negative_stage {A : Stage} (d : A.toClassicalGroup.CoverData) (h : OrthogonalSign A)
    (χ : UnitaryCharacter A.G) (hs : ∀ g, χ.val g * χ.val g = 1)
    (e : ∀ k : A.native.K, χ.val k = A.negativeDet k) :
    χ = negativeSign d := by
  rw [negativeSign,dite_eq_left (show orthogonal A.toClassicalGroup from h)]
  exact (negative_character d h).unique ⟨hs,e⟩ (negative_character d h).exists.choose_spec

end BMSZ.Howe.SmoothTower
