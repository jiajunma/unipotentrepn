import CombUnipotent.AC.Orbit
import CombUnipotent.AC.Source
import CombUnipotent.Annihilator.PBW

/-! # The two different boundedness conditions in JAMS Lemma 8.2

The annihilator lives in the universal enveloping algebra of the complex skew
matrices. The symbol module lives on the noncompact Cartan summand. We keep the
full complex isometry orbit, including in even orthogonal type.
-/

noncomputable section

namespace BMSZ.AC

open Module Orbit Orbit.Levi Analysis.SectionTen.Moment
open ClassicalSpace ClassicalSpace.PolarOrbit Counting.Continuation

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V X G : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [Group G] {Q : ClassicalSpace V} {s : Cover G Q}

/-- Matrix and vacuum coordinates separate points. The square of the character
is regular on the matrix group. -/
structure ClassicalCover (s : Cover G Q) : Prop where
  sheets : Sheet s
  faithful : Function.Injective fun g ↦ (s.rep g,s.vacuum g)
  square : ∃ p : Poly V, ∀ g, ev (s.rep g).toLinearMap p = s.vacuum g ^ 2

def matrixLie (Q : ClassicalSpace V) : LieSubalgebra ℂ (Module.End ℂ V) where
  toSubmodule := Q.g
  lie_mem' := fun hx hy ↦ (bracket (Q := Q) ⟨_,hx⟩ ⟨_,hy⟩).prop

def HC.lieMap (M : HC s X) : matrixLie Q →ₗ⁅ℂ⁆ Module.End ℂ X where
  toLinearMap := M.D
  map_lie' := M.lie _ _

def HC.fibre (M : HC s X) : Wall.Fibre (UniversalEnvelopingAlgebra ℂ (matrixLie Q)) where
  V := X
  d := UniversalEnvelopingAlgebra.lift ℂ M.lieMap

theorem HC.generator (M : HC s X) (Y : matrixLie Q) :
    M.fibre.d (UniversalEnvelopingAlgebra.ι ℂ Y) = M.D Y :=
  UniversalEnvelopingAlgebra.lift_ι_apply ℂ M.lieMap Y

/-- The radical ideal on the slice, presented in ambient matrix coordinates. -/
def sliceIdeal (Q : ClassicalSpace V) (xs : DualPart) : Ideal (Poly V) where
  carrier := {p | ∀ x ∈ Q.p, x ∈ shapeClosure Q xs → ev x p = 0}
  zero_mem' := fun _ _ _ ↦ map_zero _
  add_mem' := fun {p q} hp hq x hx h ↦ by rw [map_add,hp x hx h,hq x hx h,add_zero]
  smul_mem' := fun a p hp x hx h ↦ by rw [smul_eq_mul,map_mul,hp x hx h,mul_zero]

theorem slice_eq [FiniteDimensional ℂ V] (Q : ClassicalSpace V) (xs : DualPart)
    (h : rankLocus Q xs ⊆ shapeClosure Q xs) :
    sliceIdeal Q xs = OrbitFibre.Polarized.output Q xs := by
  ext p
  exact ⟨fun hp x hx hy ↦ hp x hx (h ⟨hx.1,hy⟩),
    fun hp x hx hy ↦ hp x hx (closure_rank Q xs hy).2⟩

variable [FiniteDimensional ℂ V]

def tracePoint (Q : ClassicalSpace V) (x : Module.End ℂ V) : Module.Dual ℂ (matrixLie Q) :=
  ((LinearMap.trace ℂ V).comp (LinearMap.mul ℂ _ x)).comp (matrixLie Q).subtype

def HC.bounded (M : HC s X) (xs : DualPart) : Prop :=
  (AV.enveloping (matrixLie Q)).av M.fibre ⊆ tracePoint Q '' shapeClosure Q xs

/-- JAMS Lemma 8.2. The two-sided annihilator variety is compared with a power
of the ideal killing the entire associated graded. This is a proof target. -/
def VoganComparison (s : Cover G Q) (xs : DualPart) : Prop :=
  ClassicalCover s → (shape Q xs).Nonempty →
  ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (M : HC s X), M.FiniteLength →
    ∀ F : Layers V X, Good F M.K → (∀ u, F.act u = M.D (HC.direction Q u)) →
      (M.bounded xs ↔ ∃ n, power F.Gr (sliceIdeal Q xs) n = ⊥)

end BMSZ.AC
