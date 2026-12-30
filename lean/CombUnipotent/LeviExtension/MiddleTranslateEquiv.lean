import CombUnipotent.LeviExtension.MiddleRelationInclusion
import CombUnipotent.LeviExtension.MiddleRelationReverse
import CombUnipotent.LeviExtension.RegularOperatorInverse
import CombUnipotent.LeviExtension.GeometricReadBaseChange
import CombUnipotent.LeviExtension.MiddleFibreRelations
import CombUnipotent.LeviExtension.RegularOmegaIntertwine
import CombUnipotent.LeviExtension.MiddleTensorFibre

/-! # Construct the quotient equivalence by descending T and its inverse -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective
open Analysis.SectionTen.Moment

variable {G W Ω : Type} [AddCommGroup W] [Module ℂ W] [Field Ω] [Algebra ℂ Ω]
    {A : Subalgebra ℂ (G → ℂ)}
    (N : Type) [AddCommGroup N] [Module ℂ N]
    [Module (Poly W) N] [IsScalarTower ℂ (Poly W) N]


/-- Construct the quotient equivalence by descending T and its inverse. -/
theorem middle_translate_equiv
    (χ : A →ₐ[ℂ] Ω)
    (D : G → End ℂ N)
    (R : G → End ℂ (End ℂ W))
    (hD : ∀ n, (fun g ↦ D g n) ∈ regular A N)
    (hR : ∀ y, (fun g ↦ R g y) ∈ regular A (End ℂ W))
    (hgen : ∀ (g : G) (b : Coordinate W) (n : N),
      D g ((MvPolynomial.X b : Poly W) • n) =
        (MvPolynomial.X (b.comp (R g)) : Poly W) • D g n)
    (D' : G → End ℂ N)
    (R' : G → End ℂ (End ℂ W))
    (hD' : ∀ n, (fun g ↦ D' g n) ∈ regular A N)
    (hR' : ∀ y, (fun g ↦ R' g y) ∈ regular A (End ℂ W))
    (hgen' : ∀ (g : G) (b : Coordinate W) (n : N),
      D' g ((MvPolynomial.X b : Poly W) • n) =
        (MvPolynomial.X (b.comp (R' g)) : Poly W) • D' g n)
    (hDD' : ∀ (g : G) (n : N), D g (D' g n) = n)
    (hD'D : ∀ (g : G) (n : N), D' g (D g n) = n)
    (hR'R : ∀ (g : G) (y : End ℂ W), R' g (R g y) = y) :
    ∀ x : Ω ⊗[ℂ] End ℂ W,
      ∃ e : ((Ω ⊗[ℂ] N) ⧸ middleFibreRelations N
          (regularOperator (regularPointMap χ (End ℂ W)) R x)) ≃ₗ[Ω]
          ((Ω ⊗[ℂ] N) ⧸ middleFibreRelations N x),
        ∀ m : Ω ⊗[ℂ] N,
          e ((middleFibreRelations N
            (regularOperator (regularPointMap χ (End ℂ W)) R x)).mkQ m) =
            (middleFibreRelations N x).mkQ
              (regularOperator (regularPointMap χ N) D m) := by
  intro x
  let T : (Ω ⊗[ℂ] N) →ₗ[Ω] (Ω ⊗[ℂ] N) :=
    regularOperator (regularPointMap χ N) D
  let U : (Ω ⊗[ℂ] End ℂ W) →ₗ[Ω] (Ω ⊗[ℂ] End ℂ W) :=
    regularOperator (regularPointMap χ (End ℂ W)) R
  let T' : (Ω ⊗[ℂ] N) →ₗ[Ω] (Ω ⊗[ℂ] N) :=
    regularOperator (regularPointMap χ N) D'
  let U' : (Ω ⊗[ℂ] End ℂ W) →ₗ[Ω] (Ω ⊗[ℂ] End ℂ W) :=
    regularOperator (regularPointMap χ (End ℂ W)) R'
  have hTT' (m : Ω ⊗[ℂ] N) : T (T' m) = m := by
    have h := LinearMap.congr_fun
      (regular_operator_inverse χ D D' hD hD' hDD') m
    simpa [T, T'] using h
  have hT'T (m : Ω ⊗[ℂ] N) : T' (T m) = m := by
    have h := LinearMap.congr_fun
      (regular_operator_inverse χ D' D hD' hD hD'D) m
    simpa [T, T'] using h
  have hU : U' (U x) = x := by
    have h := LinearMap.congr_fun
      (regular_operator_inverse χ R' R hR' hR hR'R) x
    simpa [U, U'] using h
  have hinc1 :
      middleFibreRelations N (U x) ≤
        (middleFibreRelations N x).comap T := by
    simpa [T, U] using
      (middle_relation_inclusion N x χ D R hD hR hgen)
  have hinc2 :
      middleFibreRelations N x ≤
        (middleFibreRelations N (U x)).comap T' := by
    have h := middle_relation_inclusion N (U x) χ D' R' hD' hR' hgen'
    have hx :
        regularOperator (regularPointMap χ (End ℂ W)) R' (U x) = x := by
      simpa [U'] using hU
    rw [hx] at h
    simpa [T'] using h
  let F : ((Ω ⊗[ℂ] N) ⧸ middleFibreRelations N (U x)) →ₗ[Ω]
      ((Ω ⊗[ℂ] N) ⧸ middleFibreRelations N x) :=
    (middleFibreRelations N (U x)).mapQ
      (middleFibreRelations N x) T hinc1
  let G : ((Ω ⊗[ℂ] N) ⧸ middleFibreRelations N x) →ₗ[Ω]
      ((Ω ⊗[ℂ] N) ⧸ middleFibreRelations N (U x)) :=
    (middleFibreRelations N x).mapQ
      (middleFibreRelations N (U x)) T' hinc2
  have hF (m : Ω ⊗[ℂ] N) :
      F ((middleFibreRelations N (U x)).mkQ m) =
        (middleFibreRelations N x).mkQ (T m) := by
    rfl
  have hG (m : Ω ⊗[ℂ] N) :
      G ((middleFibreRelations N x).mkQ m) =
        (middleFibreRelations N (U x)).mkQ (T' m) := by
    rfl
  have hcompGF : G.comp F = LinearMap.id := by
    apply LinearMap.ext
    intro z
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective
      (middleFibreRelations N (U x)) z
    change G (F ((middleFibreRelations N (U x)).mkQ m)) =
      (middleFibreRelations N (U x)).mkQ m
    rw [hF m, hG (T m), hT'T m]
  have hcompFG : F.comp G = LinearMap.id := by
    apply LinearMap.ext
    intro z
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective
      (middleFibreRelations N x) z
    change F (G ((middleFibreRelations N x).mkQ m)) =
      (middleFibreRelations N x).mkQ m
    rw [hG m, hF (T' m), hTT' m]
  refine ⟨LinearEquiv.ofLinear F G hcompFG hcompGF, ?_⟩
  intro m
  change F ((middleFibreRelations N (U x)).mkQ m) =
    (middleFibreRelations N x).mkQ (T m)
  exact hF m

end BMSZ.Theory.LeviExtension.CompactBase
