import CombUnipotent.Homogeneous.LiftRank
import CombUnipotent.Analysis.IntegralCycleCharacter

/-! # The full determinant on arbitrary stabilizer fibres -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct
open Stabilizer SYD AC.Bundles

variable {V W U G H K : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  [Group G] [Group H] [Group K]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {R : ClassicalSpace U}
  {s : Cover G C} {t : Cover H P} {r : Cover K R}
  {xs ys zs : DualPart} {b : Analysis.Kind}

open Characters

variable [FiniteDimensional ℂ V]

/-- Restrict the full determinant to the source stabilizer.
The vector space is unchanged. -/
def determinantAction (A : AC.Generator s ys) :
    groupAt s (orbitRanks C ys) A.base →* Module.End ℂ A.space where
  toFun g := character s 1 1 g.val • A.action g
  map_one' := by rw [Subgroup.coe_one,map_one,map_one,one_smul]
  map_mul' g h := by
    rw [Subgroup.coe_mul,map_mul,map_mul,smul_mul_assoc,mul_smul_comm,smul_smul]

theorem determinant_regular (A : AC.Generator s ys) :
    Stabilizer.Polynomial (groupAt s (orbitRanks C ys)) (coordinates s)
      (determinantAction A) := by
  intro x
  obtain ⟨p,hp⟩ := character_polynomial s 1 1
  obtain ⟨F,hF,h⟩ := A.regular x
  let q := MvPolynomial.rename (Sum.inl : Coordinate V → Coordinate V ⊕ Bool) p
  have hq : Scalar (fun z ↦ MvPolynomial.eval z q) := ⟨q,fun _ ↦ rfl⟩
  refine ⟨_,Expression.smul hq hF,fun g ↦ ?_⟩
  dsimp only [q]
  rw [MvPolynomial.eval_rename,h]
  change ev (s.rep g.val).toLinearMap p • A.action g x = _
  rw [hp]
  rfl

def determinantEntry (A : AC.Generator s ys) : AC.Generator s ys :=
  ⟨A.base,A.n,determinantAction A,determinant_regular A⟩

theorem determinant_exact {A B D : AC.Generator s ys} (h : Stabilizer.Exact A B D) :
    Stabilizer.Exact (determinantEntry A) (determinantEntry B) (determinantEntry D) := by
  obtain ⟨u,v,⟨e⟩⟩ := h
  refine ⟨u,v,⟨e.j,e.q,e.inj,e.onto,e.exact,?_,?_⟩⟩
  · intro g x
    change e.j (character s 1 1 g.val • A.atBase u g x) =
      character s 1 1 g.val • B.atBase rfl g (e.j x)
    rw [map_smul]
    exact congrArg (character s 1 1 g.val • ·) (e.left g x)
  · intro g x
    change e.q (character s 1 1 g.val • B.atBase rfl g x) =
      character s 1 1 g.val • D.atBase v g (e.q x)
    rw [map_smul]
    exact congrArg (character s 1 1 g.val • ·) (e.right g x)

/-- An exact assignment on all regular representations, preserving
both their supports and their dimensions. -/
def determinantAssignment (s : Cover G C) (ys : DualPart) :
    Assignment (full s (orbitRanks C ys)) (full s (orbitRanks C ys)) where
  onObj := determinantEntry
  exact := determinant_exact
  base _ := rfl
  rank _ := rfl

end BMSZ.Homogeneous
