import CombUnipotent.Howe.SmoothNegative
import CombUnipotent.Theory.GoodParameterSigns

/-!
# The determinant and the two sign conventions

All determinants use the defining matrix of the linear group, pulled
back to the cover. In particular every twisting character is trivial
on the covering kernel. The compact signs agree with the stage model.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind)
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots

open Analysis.SectionTen Analysis.Symplectic.Two.Fock
variable (S : ClassicalGroup)

def fullDet := Moment.determinant S.native.defining.data.rep

theorem fullDet_square (g : S.G) : fullDet S g * fullDet S g = 1 :=
  full_square (S.native.defining.data.rep g)

theorem continuous_fullDet : Continuous (fullDet S) := by
  have h (g : S.G) : fullDet S g = (S.matrix.matrix (S.native.cover.proj g)).det := by
    change LinearMap.det (S.matrix.rep (S.native.cover.proj g)).val.toLinearMap = _
    rw [← LinearMap.det_toMatrix S.space.polarBasis]
    rfl
  rw [show ⇑(fullDet S) = _ from funext h]
  exact (S.native.native.continuous.comp S.native.cover.cont).matrix_det

def determinant : UnitaryCharacter S.G where
  val := fullDet S
  cont := continuous_fullDet S
  unit g := by
    rcases mul_self_eq_one_iff.mp (fullDet_square S g) with e|e <;> simp [e]

theorem determinant_kernel (g : S.G) (hg : S.native.defining.data.rep g = 1) :
    (determinant S).val g = 1 := by
  change full (S.native.defining.data.rep g) = 1
  rw [hg,full_one]

theorem determinant_stage (A : Stage) :
    determinant A.toClassicalGroup = FinalTwist.determinant A := rfl

variable {S} (d : S.CoverData)

theorem negative_kernel (g : S.G) (hg : S.native.defining.data.rep g = 1) :
    (negativeSign d).val g = 1 := by
  by_cases h : orthogonal S
  · have k : g ∈ S.native.K := by
      change (S.native.defining.data.rep g).val ∈ S.space.compactGroup
      rw [hg]
      exact S.space.compactGroup.one_mem
    refine (negativeSign_compact d h ⟨g,k⟩).trans ?_
    change negativeDet S g = 1
    have e : negativeDet S g = negativeDet S (1 : S.G) := by rw [negativeDet,hg,negativeDet,map_one]
    exact e.trans ((negativeSign_compact d h 1).symm.trans (map_one _))
  rw [negativeSign,dite_eq_right h]
  rfl

def signAt (n : Bool) : UnitaryCharacter S.G :=
  if n then negativeSign d else determinant S

theorem sign_square (n : Bool) (g : S.G) :
    (signAt d n).val g * (signAt d n).val g = 1 := by
  cases n
  · exact fullDet_square S g
  · exact negativeSign_square d g

theorem sign_kernel (n : Bool) (g : S.G) (hg : S.native.defining.data.rep g = 1) :
    (signAt d n).val g = 1 := by
  cases n
  · exact determinant_kernel S g hg
  · exact negative_kernel d g hg

theorem sign_stage (A : Stage) (a : A.toClassicalGroup.CoverData) (n : Bool)
    (h : OrthogonalSign A) (k : A.native.K) :
    (signAt a n).val k = GoodParameter.value A n k := by
  cases n
  · rfl
  · exact negativeSign_compact a h k

theorem sign_unique (A : Stage) (a : A.toClassicalGroup.CoverData) (n : Bool)
    (h : OrthogonalSign A) (χ : UnitaryCharacter A.G)
    (sq : ∀ g, χ.val g * χ.val g = 1)
    (e : ∀ k : A.native.K, χ.val k = GoodParameter.value A n k) :
    χ = signAt a n :=
  char_ext (signs_agree a χ.cont (signAt a n).cont sq (sign_square a n)
    (fun k ↦ (e k).trans (sign_stage A a n h k).symm))

end BMSZ.Howe.SmoothTower
