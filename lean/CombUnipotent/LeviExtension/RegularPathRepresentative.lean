import CombUnipotent.LeviExtension.RegularPathPair
import CombUnipotent.LeviExtension.RegularPathEquation
import CombUnipotent.LeviExtension.RegularOmegaVectorMem
import CombUnipotent.LeviExtension.RegularOmegaVectorPoint
import CombUnipotent.LeviExtension.RegularOmegaPost
import CombUnipotent.LeviExtension.RegularPost
import CombUnipotent.LeviExtension.RegularOmegaConst
import CombUnipotent.LeviExtension.MatrixChartEntryEval

/-! # Apply the inner path equation at each fixed outer point -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct

variable {G Ω ι : Type} [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}
    (χ : A →ₐ[ℂ] Ω)
    {M : Type} [AddCommGroup M] [Module ℂ M]
    (T : G → End ℂ M) (x : Ω ⊗[ℂ] M)
    {H U : Type} [AddCommGroup U] [Module ℂ U] {B : Subalgebra ℂ (H → ℂ)}
    (ξ : B →ₐ[ℂ] Ω) (S : H → End ℂ U) (y : Ω ⊗[ℂ] U)
    (j : (Ω ⊗[ℂ] U) →ₗ[Ω] (Ω ⊗[ℂ] M))
    (L : ι → (Ω ⊗[ℂ] M) →ₗ[Ω] Ω) (d : ι → Ω)

/-- Apply the inner path equation at each fixed outer point. -/
theorem regular_path_representative (F : MvPolynomial ι ℂ)
    (hS : ∀ m : U, (fun h ↦ S h m) ∈ regular B U)
    (hF : ∀ (g : G) (h : H),
      MvPolynomial.aeval (fun i ↦ L i ((T g).baseChange Ω (x + j ((S h).baseChange Ω y))) + d i) F = 0) :
    ∀ (g : G),
      MvPolynomial.aeval (fun i ↦ L i ((T g).baseChange Ω (x + j (regularOperator (regularPointMap ξ U) S y))) + d i) F = 0 := by
  intro g
  have hinner : ∀ u : H,
      MvPolynomial.aeval
        (fun i ↦ ((L i).comp (((T g).baseChange Ω).comp j)) ((S u).baseChange Ω y) +
          (L i ((T g).baseChange Ω x) + d i)) F = 0 := by
    intro u
    have hu := hF g u
    rw [regular_path_pair (T := T) (x := x) (j := j) (L := L) (d := d)] at hu
    exact hu
  have hout := regular_path_equation (A := B) ξ S y hS
    (fun i ↦ (L i).comp (((T g).baseChange Ω).comp j))
    (fun i ↦ L i ((T g).baseChange Ω x) + d i) F hinner
  rw [regular_path_pair (T := T) (x := x) (j := j) (L := L) (d := d)]
  exact hout

end BMSZ.Theory.LeviExtension.CompactBase
