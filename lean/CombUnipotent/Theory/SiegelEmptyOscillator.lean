import CombUnipotent.Theory.SiegelCircleRallis
import CombUnipotent.Analysis.IntegralFockDoubleGroup

/-! # The oscillator on zero-dimensional Heisenberg coordinates -/

noncomputable section

namespace BMSZ.Theory.SiegelEmpty
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.Symplectic.Two.Inactive ClassicalSpace RootDensity
open ClassicalGroup.Family

def identity : Implementer 0 where
  op := ContinuousLinearEquiv.refl ℂ _
  sym := MulEquiv.refl _
  iso _ _ := rfl
  cov _ _ := rfl

def oscillator (G : Type) [Group G] [TopologicalSpace G] : Oscillator G 0 where
  atPoint _ := identity
  one _ := rfl
  mul _ _ _ := rfl
  strong _ := continuous_const

def basis {V : Type} [AddCommGroup V] [Module ℂ V] [Subsingleton V]
    (C : ClassicalSpace V) : Symplectic.Adapted C 0 where
  e := LinearEquiv.ofSubsingleton _ _
  real _ := Subsingleton.elim _ _
  quarter _ := Subsingleton.elim _ _
  metric x y := by
    rw [Subsingleton.elim x 0,Subsingleton.elim y 0]
    simp [ClassicalSpace.h]

def evolution : Fock.Evolution 0 where
  M _ := 1
  A _ := 0
  op _ := LinearMap.id
  start := rfl
  initial _ := rfl
  invertible _ := by simp
  linear _ i := Fin.elim0 i
  quantum t u x := by
    simpa [Fock.weyl] using hasDerivAt_const t (u x)

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {s t : Signature} {c : G → Analysis.Coord s.rank} {d : H → Analysis.Coord t.rank}
  (X : Defining s c) (Y : Defining t d)
  [Subsingleton (X.V →ₗ[ℂ] Y.V)] (hd : X.space.IsHoweDual Y.space)

def pair : DualPair X Y (oscillator (G × H)) where
  howe := hd
  basis := basis _
  implements a x r := by
    change Symplectic.point x r = Symplectic.point _ r
    exact congrArg (fun y ↦ Symplectic.point y r) (Subsingleton.elim _ _)

def lift (g : G) (h : H) : Fock.Lift (pair X Y hd) g h where
  path := evolution
  sign := 1
  choice := Or.inl rfl
  implements u := (one_smul ℂ u).symm
  action z x := by
    have he (v) : (pair X Y hd).basis.e v = 0 := Subsingleton.elim _ _
    rw [he,he]
    simp

end BMSZ.Theory.SiegelEmpty
