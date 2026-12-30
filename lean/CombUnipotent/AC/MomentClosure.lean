import CombUnipotent.AC.MomentBound
import CombUnipotent.AC.Orbit
import CombUnipotent.Moment.Lemma44

/-! # The full moment inclusion in Lemma 8.5, in the actual PBW trace coordinates -/

noncomputable section

namespace BMSZ.AC.ClassicalOrbit
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open scoped Classical
open Analysis.SectionTen.Moment BMSZ.Orbit BMSZ.Orbit.Levi
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle
attribute [local instance 2000] LieRing.ofAssociativeRing
open MvPolynomial

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
  [FiniteDimensional ℂ V]

/-- A point of the joint image need only belong to the prescribed closure. -/
theorem matrix_closed {S : Set (Dual ℂ (matrixLie Q))} {ys : DualPart}
    (h : ∀ η ∈ S, matrix Q η ∈ shapeClosure Q ys) :
    AV.closure S ⊆ tracePoint Q '' shapeClosure Q ys := by
  let := BMSZ.Orbit.Zariski.topology (Module.End ℂ V)
  intro ξ hξ
  refine ⟨matrix Q ξ,?_,recover _⟩
  apply mem_closure_iff.mpr
  intro U hu hU
  obtain ⟨f,hf,hn,hs⟩ := hu _ hU
  obtain ⟨p,hp⟩ := write_poly hf
  by_contra hempty
  apply hn
  rw [← hp]
  refine matrix_vanish hξ p fun η hη ↦ ?_
  rw [hp]
  exact by_contra fun he ↦ hempty (mem_closure_iff.mp (h η hη) U hu (hs _ he))

end BMSZ.AC.ClassicalOrbit

namespace BMSZ.AC.IdealTransfer
open Module Howe ClassicalSpace Analysis.SectionTen.Moment Fock
open BMSZ.Orbit BMSZ.Orbit.Levi Counting.Continuation Theory.Annihilator Symbols
open ClassicalOrbit
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V W X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [AddCommGroup X] [Module ℂ X]
  {P : ClassicalSpace V} {Q : ClassicalSpace W} (hd : P.IsHoweDual Q)
  {ρ : (V →ₗ[ℂ] W) →ₗ[ℂ] End ℂ X}
  (h : Quantization.CCR (P.howeSpace Q hd) ρ) [Nontrivial X]

include hd in
/-- Use one joint vector for both normalized moments. No invariance of the
source subset under scalar multiplication is used. -/
theorem full_moment {xs ys : DualPart}
    (hi : P.momentRight Q ⁻¹' shapeClosure Q ys ⊆ P.momentLeft Q ⁻¹' shapeClosure P xs)
    (f : V →ₗ[ℂ] W) (hf : halfRight P Q f ∈ tracePoint Q '' shapeClosure Q ys) :
    matrix P (halfLeft P Q f) ∈ shapeClosure P xs := by
  obtain ⟨g,hl,hr⟩ := pair_scale P Q (2 : ℂ)⁻¹ f
  obtain ⟨y,hy,he⟩ := hf
  have hg := BMSZ.Moment.Mode.moments_skew P Q hd g
  unfold halfRight at he
  rw [← hr] at he
  have eqn := Symbols.trace_inj (Q := Q) (closure_rank Q ys hy).1 hg.2 he
  have hR : P.momentRight Q g ∈ shapeClosure Q ys := eqn ▸ hy
  unfold halfLeft
  rw [← hl,retract hg.1]
  exact hi hR

/-- The transferred ideal is bounded by the full target orbit whenever the
source bound and the inclusion on the entire Hom space in Lemma 8.5 hold. -/
theorem transferred_bound (J : TwoSidedIdeal (algebra Q))
    (hJ : ∀ (g : Q.isometryGroup) (u : algebra Q), u ∈ J → Isometry.twist g u ∈ J)
    {xs ys : DualPart}
    (hs : (AV.enveloping (matrixLie Q)).variety J ⊆ tracePoint Q '' shapeClosure Q ys)
    (hi : P.momentRight Q ⁻¹' shapeClosure Q ys ⊆ P.momentLeft Q ⁻¹' shapeClosure P xs) :
    (AV.enveloping (matrixLie P)).variety (transferred hd h J) ⊆
      tracePoint P '' shapeClosure P xs := by
  refine (moment_bound hd h J hJ).trans (matrix_closed ?_)
  rintro _ ⟨f,hf,rfl⟩
  exact full_moment hd hi f (hs hf)

end BMSZ.AC.IdealTransfer
