import CombUnipotent.Howe.CenterRegistry
import CombUnipotent.Howe.ProjectionDerivatives

/-!
# The invariant center at a zero rank

The Lie algebra of an isometry group in dimension zero or one is
zero. Consequently every element of its enveloping algebra is a
scalar. Evaluation at the empty parameter computes this scalar in
any Harish-Chandra realization, also on the genuine initial line.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.Positive Analysis.Symplectic Analysis.StarExact _root_.ILS
open scoped Classical
open Theory.GoodTower Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.RootDensity Analysis.Heisenberg MeasureTheory
open Analysis.Positive.ClassicalRoots Construction RowCharacters
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Heisenberg.TensorIdentification Orbit

open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer
open Analysis.OpenCell.Compact Analysis.Polar.Lie
open scoped ComplexConjugate

open GoodOscillator Module

theorem tiny_skew {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (C : ClassicalSpace V) (h : finrank ℂ V ≤ 1) {X : Module.End ℂ V} (hx : X ∈ C.g) :
    X = 0 := by
  rcases Nat.eq_zero_or_pos (finrank ℂ V) with e | hp
  · have := Module.finrank_zero_iff.mp e
    exact Subsingleton.elim _ _
  obtain ⟨c,hc,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one (by omega) X
  ext x
  apply C.nondegenerate.1
  intro y
  have he := hx x y
  rw [hc] at he ⊢
  simp only [LinearMap.smul_apply,LinearMap.id_apply,map_smul,smul_eq_mul] at he ⊢
  exact (mul_eq_zero.mp (by rw [two_mul];exact he : (2 : ℂ) * (c * C.B x y) = 0)).resolve_left
    (by norm_num)

variable {S : ClassicalGroup} {B : Type} [Ring B] [Algebra ℂ B]
  {D : Directions S.G B} (v : Realization S D)
  {Z : Type} {C : Center S.sig Z B} (hd : S.sig.dim ≤ 1)

include hd

theorem tiny_lie (a : S.CoverData) (X : realLie a) : X = 0 := by
  obtain ⟨Y,hY,hy⟩ := X.prop
  apply Subtype.ext
  have hz := tiny_skew S.space ((defining_dim S).trans_le hd) hY.1
  rw [← hy,hz,map_zero]
  rfl

include v in
theorem tiny_envelope (b : B) : ∃ c : ℂ, b = c • (1 : B) := by
  have hs : v.tangent ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨X,rfl⟩
    simp [Realization.element,tiny_lie hd v.cover X]
  have h : b ∈ Algebra.adjoin ℂ (v.tangent : Set B) := by rw [v.tangent_generates];trivial
  refine Algebra.adjoin_induction (motive := fun z _ ↦ ∃ c : ℂ, z = c • (1 : B)) ?_ ?_ ?_ ?_ h
  · intro z hz
    exact ⟨0,by rw [zero_smul];exact hs hz⟩
  · intro c
    exact ⟨c, Algebra.algebraMap_eq_smul_one c⟩
  · rintro _ _ _ _ ⟨c,rfl⟩ ⟨d,rfl⟩
    exact ⟨c+d,(add_smul _ _ _).symm⟩
  · rintro _ _ _ _ ⟨c,rfl⟩ ⟨d,rfl⟩
    exact ⟨c*d,by rw [smul_mul_assoc,one_mul,smul_smul]⟩

theorem tiny_center (H : v.HarishChandra C) (z : Z) : C.incl z = C.character [] z • (1 : B) := by
  obtain ⟨c,hc⟩ := tiny_envelope v hd (C.incl z)
  obtain ⟨F,hf,_⟩ := H.evaluations [] (by simp;omega)
  change _ = C.eval [] z • _
  rw [← hf,hc,map_smul,F.first,smul_eq_mul,mul_one]

omit hd in
theorem seed_character (P : Choices) (p : Paint []) {Z : Type}
    {z : Center (groupAt p.kind p.sign).sig Z (rowAlgebra p)}
    (H : (GoodOscillator.standard (atCover p)).HarishChandra z) :
    Infinitesimal (rowDiff P p) z.incl (z.character []) := by
  have k : (groupAt p.kind p.sign).sig.dim ≤ 1 := by rw [empty_dimension];split <;> decide
  intro y x
  rw [tiny_center _ k H y,map_smul,map_one]
  rfl

end BMSZ.Theory.Paper.Howe
