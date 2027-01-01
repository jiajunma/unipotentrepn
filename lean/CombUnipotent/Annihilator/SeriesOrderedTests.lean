import CombUnipotent.Annihilator.SeriesWindowTrace

/-! # Ordered tests of the residual pair

Use the same enveloping element and full compact group element in every
coordinate of the family. Only the compressed trace depends on the choices
of projection spaces and splittings.
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {ι : Type}

/-- Simultaneous evaluation of an element of the pair algebra. -/
def jointTuple (X : ι → HCModule S) (a : S.PairAlgebra) :
    ∀ i, Module.End ℂ (X i).M.V := fun i ↦ (X i).joint.d a

/-- First act by the compact operator, then by the enveloping algebra. -/
def orderedTuple (X : ι → HCModule S) (t : D.U × S.K.G) :
    ∀ i, Module.End ℂ (X i).M.V := fun i ↦ (X i).M.d t.1 * (X i).action t.2

/-- Simultaneous linear combinations of ordered operators. -/
def orderedSpan (X : ι → HCModule S) : Submodule ℂ (∀ i, Module.End ℂ (X i).M.V) :=
  Submodule.span ℂ (Set.range (orderedTuple X))

variable {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]

/-- Trace on the indicated window in a simultaneous family. -/
def tupleTrace (X : ι → HCModule S) (u : ∀ i, W i →ₗ[ℂ] (X i).M.V)
    (p : ∀ i, (X i).M.V →ₗ[ℂ] W i) (i : ι) (b : ∀ j, Module.End ℂ (X j).M.V) : ℂ :=
  LinearMap.trace ℂ (W i) ((p i).comp ((b i).comp (u i)))

/-- The residual trace function in the variables used by the distribution test. -/
def orderedTrace (X : ι → HCModule S) (u : ∀ i, W i →ₗ[ℂ] (X i).M.V)
    (p : ∀ i, (X i).M.V →ₗ[ℂ] W i) (i : ι) (t : D.U × S.K.G) : ℂ :=
  tupleTrace X u p i (orderedTuple X t)

end BMSZ.Counting.Continuation.AV.Packet
