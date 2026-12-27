import CombUnipotent.Theory.GoodSingletonModel

/-! # Differentiated actions of the trivial group -/

noncomputable section

namespace BMSZ.Theory.GoodSingleton
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower
open GoodCoinvariant Analysis.SectionTen.Moment.Cycle.Stabilizer
open FamilyBounds GoodParameter
open Analysis.Heisenberg Analysis.SectionTen

def atOne : Module.End ℂ ℂ →ₐ[ℂ] ℂ where
  toFun f := f 1
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' f g := by
    change f (g 1) = f 1 * g 1
    have h := f.map_smul (g 1) (1 : ℂ)
    rw [smul_eq_mul,mul_one,smul_eq_mul,mul_comm] at h
    exact h
  commutes' z := mul_one z

variable {S : Stage} {Y : Smooth S} (L : Line Y)

/-- The enveloping algebra character obtained from the line. -/
def augmentation : S.R →ₐ[ℂ] ℂ :=
  atOne.comp ((L.coord.toLinearEquiv.conjAlgEquiv ℂ).toAlgHom.comp Y.d)

variable [Subsingleton S.G]

theorem on_generators (r : S.dirs.generators) : augmentation L r.val = 0 := by
  have h := Y.compat r (L.coord.symm 1) L.coord.toContinuousLinearMap
  have e (u : ℝ) : Y.π (S.dirs.curve r u) = 1 := by
    rw [Subsingleton.elim (S.dirs.curve r u) 1,map_one]
  simp only [e] at h
  exact h.unique (hasDerivAt_const _ _)

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- The same character gives the differentiated action on the full
quotient, even before it is known to be one-dimensional. -/
theorem compatible (π : S.G →* (E →L[ℂ] E)) :
    Compatible S.dirs π ((Algebra.ofId ℂ (Module.End ℂ E)).comp (augmentation L)) := by
  intro r v f
  have e (u : ℝ) : π (S.dirs.curve r u) = 1 := by
    rw [Subsingleton.elim (S.dirs.curve r u) 1,map_one]
  simp only [e,AlgHom.comp_apply,on_generators,map_zero,LinearMap.zero_apply]
  exact hasDerivAt_const _ _

end BMSZ.Theory.GoodSingleton
