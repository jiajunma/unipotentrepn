import CombUnipotent.Analysis.IntegralCompactNative
import CombUnipotent.Analysis.IntegralCycleAssignment

/-! # Realizing any continuous compact vacuum character on an explicit matrix cover -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.PolynomialImage
open Module
open scoped Classical

open MeasureTheory MvPolynomial QuotientDual
open scoped ComplexConjugate

open _root_.ILS BMSZ.Orbit BMSZ.Orbit.MYD BMSZ.ClassicalSpace.PolarOrbit
open InductionStep Symplectic
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open

variable {S : Stage} {I : Type} [Fintype I] {P : Paths S.V S.G I}
  {Z : Associated.{0} (Poly S.V) S.native.K MarkedCycle}

/-- A matrix group with a central scalar records the compact vacuum character. -/
def scalarCover (S : Stage) : BMSZ.ClassicalSpace.PolarOrbit.Cover
    (S.space.complexK × ℂˣ) S.space where
  rep := S.space.complexK.subtype.comp (MonoidHom.fst _ _)
  compact g := g.1.prop
  onto g hg := ⟨(⟨g,hg⟩,1),rfl⟩
  vacuum := (Units.coeHom ℂ).comp (MonoidHom.snd _ _)

def realCompact (S : Stage) : S.native.K →* S.space.complexK where
  toFun k := ⟨(S.native.defining.data.rep k.val).val,by
    have hk : (S.native.defining.data.rep k.val).val ∈ S.space.compactGroup := k.prop
    exact ⟨hk.1.1,hk.2⟩⟩
  map_one' := Subtype.ext (congrArg (fun A : S.space.realGroup ↦ A.val) (map_one S.native.defining.data.rep))
  map_mul' k l := Subtype.ext (congrArg (fun A : S.space.realGroup ↦ A.val)
    (map_mul S.native.defining.data.rep k.val l.val))

def realLift (S : Stage) (χ : S.native.K →* ℂ) :
    S.native.K →* S.space.complexK × ℂˣ :=
  (realCompact S).prod χ.toHomUnits

theorem real_matrix (S : Stage) (χ : S.native.K →* ℂ) (hc : Continuous χ) :
    RealMatrix (scalarCover S) (realLift S χ) :=
  native_matrix (S := S) (fun _ ↦ rfl) hc

def adjusted (S : Stage) (η : S.space.complexK →* ℂ) : S.space.complexK × ℂˣ →* ℂ where
  toFun g := η g.1 * (g.2⁻¹ : ℂˣ).val
  map_one' := by simp
  map_mul' g k := by simp only [Prod.fst_mul,Prod.snd_mul,map_mul,mul_inv_rev,Units.val_mul]; ac_rfl

theorem normal (S : Stage) (η : S.space.complexK →* ℂ) :
    Cycle.Normal (scalarCover S) (adjusted S η) := by
  rintro ⟨g,c⟩ hg
  have he : g = 1 := Subtype.ext hg
  subst g
  change η (1 : S.space.complexK)⁻¹ * ((c⁻¹)⁻¹ : ℂˣ).val = c.val
  rw [inv_one,map_one,one_mul,inv_inv]

end BMSZ.Analysis.SectionTen.Moment.PolynomialImage
