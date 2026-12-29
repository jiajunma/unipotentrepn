import CombUnipotent.AC.NativeSmoothMap

/-! # Lemma 8.5 for the given smooth full lift in every dual signature -/

noncomputable section
namespace BMSZ.AC
open Module Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open Analysis.Symplectic Analysis.Heisenberg Fock.Schrodinger
open Analysis.StarExact.Decay Analysis.QuotientDual
open ClassicalSpace ClassicalSpace.PolarOrbit
open Cycle.Stabilizer.SquareRoot ClassicalGroup
open scoped TensorProduct

open Orbit Orbit.Levi OrbitFibre Bundles Cycle Cayley.KS
open Homogeneous hiding Poly
open scoped Fibres
open Analysis MeasureTheory Analysis.RootDensity Topology LocalAssumptions

set_option maxHeartbeats 1800000

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)

namespace Native

/-- A chart fixed before the source representation, the two orbits and the filtration.
The map on the compact-finite vectors is specified on every native pure class. -/
def WithProjection : Prop :=
  ∃ (d : ℕ) (α : (Fin d → ℂ) →ₗ[ℂ] (A.V →ₗ[ℂ] S.V))
    (β : (Fin d → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)),
    letI := (pullback α β).toAlgebra
    letI := (pullback β α).toAlgebra
    ∃ (a : ClassicalLift.Points A → Pol (Fin d) → Pol (Fin d))
      (b : TargetMove (Poly A.V) (Poly S.V) (ClassicalLift.Points S) a)
      (Z : Model (ClassicalLift.source S A) (ClassicalLift.target S A) α β b),
      let := moment_tower (of_pullback α β Z.src)
      let := moment_tower (of_pullback β α Z.tgt)
      let := moment_comm (V := A.V) (W := S.V) (ι := Fin d)
      let := moment_scalar (V := A.V) (ι := Fin d)
      Z.PolynomialResults ∧ VacuumComparison P Z ∧
      ∃ e : Pol (Fin d) ≃ₗ[ℂ] vacuumPart P,
        Z.VacuumMap (Fock.Schrodinger.op P.model.basis) (Analysis.Vacuum.vector P.dim) e ∧
        ∀ (E : Type) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
          (π : A.G →* (E →L[ℂ] E)), CasselmanWallach P.source π →
          ∀ (M : HC (ClassicalLift.source S A) (FinitePart A π))
            (N : HC (ClassicalLift.target S A) (FinitePart S (full P.ω π))),
            RealizesFinite P.source π M (FinitePart A π).subtype → M.FiniteLength →
            RealizesFinite P.target (full P.ω π) N (FinitePart S (full P.ω π)).subtype →
            N.FiniteLength →
          ∃ T, Action P Z e M (nativeRelations P Z M) T ∧
          ∃ p : HC.Projection T N,
            PureProjection P π Z M (FinitePart A π).subtype N T p ∧
            (∀ p', PureProjection P π Z M (FinitePart A π).subtype N T p' → p' = p) ∧
            ∀ xs ys, (shape S.space xs).Nonempty →
              S.space.momentRight A.space ⁻¹' shapeClosure A.space ys ⊆
                S.space.momentLeft A.space ⁻¹' shapeClosure S.space xs →
              M.bounded ys →
              T.bounded xs ∧ (HC.sub p.respects.ker).bounded xs ∧ N.bounded xs

theorem with_projection [DenseOrbit (ClassicalLift.target S A)] : WithProjection P := by
  obtain ⟨d,α,β,a,b,Z,hZ,hv,e,_,_,h,action,upper,_⟩ := annihilator P
  letI := (pullback α β).toAlgebra
  letI := (pullback β α).toAlgebra
  let := moment_tower (of_pullback α β Z.src)
  let := moment_tower (of_pullback β α Z.tgt)
  let := moment_comm (V := A.V) (W := S.V) (ι := Fin d)
  let := moment_scalar (V := A.V) (ι := Fin d)
  refine ⟨d,α,β,a,b,Z,hZ,hv,e,h,?_⟩
  intro E _ _ _ _ π hπ M N hm hl hn hN
  obtain ⟨T,hT⟩ := action _ M hl
  obtain ⟨p,hp,hu⟩ := pure_projection h hπ hm hl hT hn hN
  refine ⟨T,hT,p,hp,hu,?_⟩
  intro xs ys hx hi hb
  have hA := (upper _ M hl T hT xs ys hx hi hb).1
  exact ⟨hA,p.seq.bounded_iff.mp hA⟩

/-- The smooth assertion in the two intrinsic compact-finite models. -/
def Smooth : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    (π : A.G →* (E →L[ℂ] E)), CasselmanWallach P.source π →
    (∃! M : HC (ClassicalLift.source S A) (FinitePart A π),
      RealizesFinite P.source π M (FinitePart A π).subtype ∧ M.FiniteLength) ∧
    (∃! N : HC (ClassicalLift.target S A) (FinitePart S (full P.ω π)),
      RealizesFinite P.target (full P.ω π) N (FinitePart S (full P.ω π)).subtype ∧
      N.FiniteLength) ∧
    ∀ (M : HC (ClassicalLift.source S A) (FinitePart A π))
      (N : HC (ClassicalLift.target S A) (FinitePart S (full P.ω π))),
      RealizesFinite P.source π M (FinitePart A π).subtype → M.FiniteLength →
      RealizesFinite P.target (full P.ω π) N (FinitePart S (full P.ω π)).subtype →
      N.FiniteLength →
      ∀ xs ys, (shape S.space xs).Nonempty →
        S.space.momentRight A.space ⁻¹' shapeClosure A.space ys ⊆
          S.space.momentLeft A.space ⁻¹' shapeClosure S.space xs →
        M.bounded ys → N.bounded xs

theorem WithProjection.smooth (h : WithProjection P) : Smooth P := by
  intro E _ _ _ _ π hπ
  refine ⟨source_coordinates P hπ,target_coordinates P (P.full_casselmanWallach hπ),?_⟩
  intro M N hm hl hn hN xs ys hx hi hb
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ht⟩ := h
  obtain ⟨_,_,_,_,_,upper⟩ := ht _ π hπ M N hm hl hn hN
  exact (upper xs ys hx hi hb).2.2

theorem smooth_bounded [DenseOrbit (ClassicalLift.target S A)] : Smooth P :=
  WithProjection.smooth P (with_projection P)

end Native

theorem lemma_8_5_signatures (s a : Analysis.RootDensity.Signature)
    (hd : a.kind = s.kind.dual)
    [DenseOrbit (ClassicalLift.target (ClassicalGroup.standardGroup s)
      (ClassicalGroup.standardGroup a))] :
    Native.WithProjection (ClassicalGroup.standardPair s a hd) ∧
    Native.Smooth (ClassicalGroup.standardPair s a hd) :=
  ⟨Native.with_projection _,Native.smooth_bounded _⟩

end BMSZ.AC
