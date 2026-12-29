import CombUnipotent.Analysis.NativeRallisGraphOperator
import CombUnipotent.Analysis.NativeRallisGraphProjection

/-! # Equivalence of character equality and a common dense graph -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two Analysis.StarExact
open Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open MeasureTheory hiding average
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis.CW.Images.Ordinary
open WavefrontRow.Incidence.Germs.Column
open InducedUnitary (operators)
attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv

variable {R : ClassicalGroup} {A B : Theory.Action R.G}

namespace Hecke


namespace CommonGraph
variable {N : Submodule ℂ (A.V × B.V)}

def left (N : Submodule ℂ (A.V × B.V)) : N →L[ℂ] A.V :=
  (ContinuousLinearMap.fst ℂ A.V B.V).comp N.subtypeL

def right (N : Submodule ℂ (A.V × B.V)) : N →L[ℂ] B.V :=
  (ContinuousLinearMap.snd ℂ A.V B.V).comp N.subtypeL

variable (p : CommonGraph A B N)
    (a : Admitted R A) (b : Admitted R B) (f : tests R)

def onGraph : N →L[ℂ] N :=
  (((evaluation a f).op.prodMap (evaluation b f).op).comp N.subtypeL).codRestrict N
    (fun z ↦ p.preserves a b f z.prop)

include p

theorem dense_left (s : A.Simple) : DenseRange (left N) := by
  intro x
  refine closure_mono ?_ (p.left_dense s x)
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨⟨z,hz⟩,rfl⟩

theorem dense_right (s : B.Simple) : DenseRange (right N) := by
  intro x
  refine closure_mono ?_ (p.right_dense s x)
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨⟨z,hz⟩,rfl⟩

theorem onGraph_finite : FiniteDimensional ℂ (p.onGraph a b f).range := by
  let T := (evaluation a f).op
  have : FiniteDimensional ℂ T.range := (evaluation a f).finite
  let U : (p.onGraph a b f).range →ₗ[ℂ] T.range :=
    (left N).toLinearMap.restrict (by rintro _ ⟨x,rfl⟩; exact ⟨left N x,rfl⟩)
  exact FiniteDimensional.of_injective U
    (fun _ _ h ↦ Subtype.ext (p.first_injective (congrArg Subtype.val h)))

theorem trace_eq (sa : A.Simple) (sb : B.Simple) : trace a = trace b := by
  apply LinearMap.ext
  intro φ
  let T := p.onGraph a b φ
  have := p.onGraph_finite a b φ
  have hx := FiniteTrace.dense T (evaluation a φ).op (left N)
    p.first_injective (p.dense_left sa) (fun _ ↦ rfl)
  have hy := FiniteTrace.dense T (evaluation b φ).op (right N)
    p.second_injective (p.dense_right sb) (fun _ ↦ rfl)
  exact hx.symm.trans hy

end CommonGraph

theorem trace_iff_graph (a : Admitted R A) (b : Admitted R B)
    (sa : A.Simple) (sb : B.Simple) :
    trace a = trace b ↔ ∃ N, CommonGraph A B N :=
  ⟨graph_of_trace a b sa sb,fun ⟨_,p⟩ ↦ p.trace_eq a b sa sb⟩

end Hecke
end OscillatorChoice.Rallis.CW.Images.Ordinary
end BMSZ.Theory.GoodIntegral
