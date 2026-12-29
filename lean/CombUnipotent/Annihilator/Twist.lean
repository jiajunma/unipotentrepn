import CombUnipotent.Annihilator.ComparisonMatrix
import CombUnipotent.Annihilator.Localized
import CombUnipotent.Annihilator.SingularEvaluation

/-!
# Rank one twisting and Duflo's theorem

The twisting statements concern individual modules and their two-term
complexes. Their hypotheses contain neither cells nor any order on ideals.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I}

/-- Simple roots of the ambient system, as opposed to those of the
possibly smaller integral root system. -/
def Flag.Roots.simples (R : B.Roots) := {a : R.positive // R.simpleIntegral 0 a}

def Flag.Roots.Generated (R : B.Roots) :=
  Subgroup.closure (Set.range fun a : R.simples ↦ R.reflection a.val) = ⊤

/-- A choice of root denominator and inner representative lifting
the corresponding reflection on the full Cartan subalgebra. -/
structure RootLift (a : R.simples) where
  f : D.L
  root : B.HasRoot (-a.val.val) f
  index : ℕ
  nil : (LieAlgebra.ad ℂ D.L f)^index = 0
  w : Module.End ℂ D.L
  inner : D.Inner w
  reflect (H : B.h) : w H.val = H.val - a.val.val H • (R.coroot a.val.val).val
  twist : D.U ≃ₐ[ℂ] D.U
  lift (x) : twist (D.gen x) = D.gen (w x)

/-- A localization with its twisted kernel and cokernel. Denominator
torsion is specified explicitly, so a zero localization is allowed
exactly when the denominator is locally nilpotent. -/
structure RootComplex {a : R.simples} (r : RootLift a) (Y : HighestLabels B I)
    (M : Fibre D.U) where
  N : Fibre D.U
  data : Denominators (D.gen r.f) M N
  onto : Function.Surjective (N.d (D.gen r.f))
  torsion (x : M.V) : data.loc x = 0 ↔ ∃ n : ℕ, ((M.d (D.gen r.f))^n) x = 0
  kernel : Fibre D.U
  cokernel : Fibre D.U
  first : kernel.V →ₗ[ℂ] M.V
  last : N.V →ₗ[ℂ] cokernel.V
  injective : Function.Injective first
  surjective : Function.Surjective last
  left : LinearMap.range first = LinearMap.ker data.loc
  right : LinearMap.range data.loc = LinearMap.ker last
  pull (u x) : first (kernel.d u x) = M.d (r.twist u) (first x)
  push (u x) : cokernel.d u (last x) = last (N.d (r.twist u) x)
  minus : List I
  plus : List I
  low : Series kernel Y.obj ⊤ minus
  high : Series cokernel Y.obj ⊤ plus

def RootComplex.euler {a : R.simples} {r : RootLift a} {M : Fibre D.U}
    (C : RootComplex r Y M) : KGroup I := classOf C.plus - classOf C.minus

namespace Standards
variable (Z : Standards R Y)

/-- Only standards and simples need to be represented. -/
structure Twisting (a : R.simples) where
  lift : RootLift a
  onSimple (i : I) : RootComplex lift Y (Y.obj i)
  onVerma (ν : B.Weight) : RootComplex lift Y (Z.obj ν)

def TwistExistence : Prop := ∀ a : R.simples, Nonempty (Z.Twisting a)

def TwistAdditivity : Prop :=
  ∀ (a : R.simples) (C : Z.Twisting a) (ν : B.Weight),
    (C.onVerma ν).euler = ((Z.factors ν).map fun i ↦ (C.onSimple i).euler).sum

def TwistVerma : Prop :=
  ∀ (a : R.simples) (C : Z.Twisting a) (ν : B.Weight),
    (C.onVerma ν).euler = Z.verma ((R.reflection a.val).val ν)

/-- Duflo, with the central character kept explicit. -/
def DufloAt (c : Central R) : Prop :=
  ∀ ν J, PrimitiveAt (c.χ ν) J →
    ∃ w : R.weyl, (Y.obj (Z.label (w.val ν))).ann = J

end Standards
end BMSZ.Counting.Continuation.AV

namespace BMSZ.LocalAssumptions
open Counting.Continuation.AV

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I}

class Twisting (Z : Standards R Y) : Prop where
  generation : R.Generated
  existence : Z.TwistExistence
  additivity : Z.TwistAdditivity
  verma : Z.TwistVerma

class Duflo (Z : Standards R Y) : Prop where
  primitive (c : Central R) : Z.DufloAt c

end BMSZ.LocalAssumptions
