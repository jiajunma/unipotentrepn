import CombUnipotent.AC.ArcIdeal
import CombUnipotent.Analysis.IntegralLeviProjectiveKernel
import CombUnipotent.Theory.CentralExtension

/-!
# Central elements along full Cayley arcs

Change the grading to the positive one while retaining the
bilinear form. The corresponding compact complex group contains
all isometries of that form. The action on the whole center is
trivial along rational arcs.
-/

noncomputable section
namespace BMSZ.Howe.CenterIndex
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open BMSZ.AC BMSZ.AC.Isometry BMSZ.Theory
open scoped Classical Topology
open Filter Graded Symbols UniversalEnvelopingAlgebra
attribute [local instance 2000] LieRing.ofAssociativeRing
variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}

def forget (g : (positive Q).complexK) : Q.isometryGroup := ⟨g.val,g.prop.1⟩

def complete (g : Q.isometryGroup) : (positive Q).complexK := ⟨g.val,g.prop,fun _ ↦ rfl⟩

def centralAction (Q : ClassicalSpace V) :
    (positive Q).complexK →* Equiv.Perm (Subalgebra.center ℂ (algebra Q)) where
  toFun g :=
    { toFun := Central.onCenter (twist (forget g))
      invFun := Central.onCenter (twist (forget g)).symm
      left_inv x := Subtype.ext ((twist (forget g)).symm_apply_apply x.val)
      right_inv x := Subtype.ext ((twist (forget g)).apply_symm_apply x.val) }
  map_one' := by
    apply Equiv.ext
    intro x
    exact Subtype.ext (twist_one x.val)
  map_mul' g h := by
    apply Equiv.ext
    intro x
    exact Subtype.ext (twist_mul (forget g) (forget h) x.val)

theorem central_apply (g : (positive Q).complexK)
    (x : Subalgebra.center ℂ (algebra Q)) :
    (centralAction Q g x).val = twist (forget g) x.val := rfl

variable [FiniteDimensional ℂ V]

theorem arc_center (A : AC.Isometry.Arc Q) (x : Subalgebra.center ℂ (algebra Q)) :
    twist (A.r 1) x.val = x.val := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro φ
  rw [map_sub,sub_eq_zero]
  have h := A.rational x.val φ
  have h₀ : ∀ᶠ z in 𝓝 (0:ℂ), HasDerivAt (fun t ↦ φ (twist (A.r t) x.val)) 0 z := by
    filter_upwards [eventually_eventually_nhds.mpr A.near] with z hz
    have he := (h.differentiable hz).hasDerivAt
    rw [A.derivative hz,AC.Isometry.comm,Subalgebra.mem_center_iff.mp x.prop,
      sub_self,map_zero,map_zero] at he
    exact he
  simpa only [A.start,twist_one] using h.constant A.near A.last h₀

theorem cayley_center (Q : ClassicalSpace V) : CayleyTrivial (centralAction Q) := by
  intro g hg
  apply Equiv.ext
  intro x
  obtain ⟨A,ha⟩ := AC.Isometry.path (forget g) hg
  apply Subtype.ext
  rw [central_apply,← ha,arc_center]
  rfl

end BMSZ.Howe.CenterIndex
