import CombUnipotent.AC.ArcCoordinates

/-! # Rationality of arbitrary translated words along an isometry arc -/

noncomputable section
namespace BMSZ.AC.Isometry
open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical Topology ComplexConjugate
open Filter Graded
open Symbols UniversalEnvelopingAlgebra

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

variable [FiniteDimensional ℂ V]

namespace Arc

variable (A : Arc Q)

theorem rational_lie (x : matrixLie Q) (l : Module.Dual ℂ (matrixLie Q)) :
    FracOn A.domain (fun z ↦ l (adjoint (A.r z) x)) := by
  obtain ⟨f,hf⟩ := matrix_test l
  have h := ((A.forward.mul (RationalEnd.const _ x.val)).mul A.backward).coord f
  exact h.congr fun z _ ↦ hf (adjoint (A.r z) x)

theorem rational (u : algebra Q) (φ : Module.Dual ℂ (algebra Q)) :
    FracOn A.domain (fun z ↦ φ (twist (A.r z) u)) := by
  let i := ι ℂ (L := matrixLie Q)
  have hu : u ∈ Algebra.adjoin ℂ (Set.range i) := by
    rw [show Algebra.adjoin ℂ (Set.range i) = ⊤ from AV.enveloping_generated (matrixLie Q)]
    trivial
  induction hu using Algebra.adjoin_induction generalizing φ with
  | mem u hu =>
    obtain ⟨x,rfl⟩ := hu
    simp only [i,twist_gen]
    exact A.rational_lie x (φ.comp i.toLinearMap)
  | algebraMap c =>
    simp only [AlgEquiv.commutes]
    exact FracOn.const _ _
  | add u v _ _ h k =>
    simp only [map_add]
    exact (h φ).add (k φ)
  | mul u v _ _ h k =>
    obtain ⟨n,f,g,he,_⟩ := product_tests u 0 φ
    simp only [map_mul,he]
    exact FracOn.sum _ (fun j ↦ (h (f j)).mul (k (g j)))

end Arc

end BMSZ.AC.Isometry
