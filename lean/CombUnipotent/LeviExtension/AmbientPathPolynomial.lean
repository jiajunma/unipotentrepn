import CombUnipotent.LeviExtension.AmbientPathBase
import CombUnipotent.LeviExtension.AmbientPathTime
import CombUnipotent.LeviExtension.RegularPathTransfer
import CombUnipotent.LeviExtension.GeometricReadBaseChange
import CombUnipotent.LeviExtension.MatrixChartEntryEval

/-! # Complex path vanishing transfers to the base-changed endpoint -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct
variable {Ω M U ι : Type} [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup U] [Module ℂ U]
    (T : End ℂ M) (S : End ℂ U) (j : U →ₗ[ℂ] M)
    (x : M) (y : U) (L : ι → Dual ℂ M) (d e : ι → ℂ)

/-- Complex path vanishing transfers to the base-changed endpoint. -/
theorem ambient_path_polynomial (F : MvPolynomial ι ℂ) (hF : ∀ a : ℂ, MvPolynomial.aeval (fun i ↦ L i (T (a • x + j (S y))) + (d i + a * e i)) F = 0) (c : Ω) : MvPolynomial.aeval (fun i ↦ geometricRead Ω (L i) (T.baseChange Ω (c • ((1 : Ω) ⊗ₜ[ℂ] x) + j.lTensor Ω ((S.baseChange Ω) ((1 : Ω) ⊗ₜ[ℂ] y)))) + (algebraMap ℂ Ω (d i) + c * algebraMap ℂ Ω (e i))) F = 0 := by
  have hside : ∀ a : ℂ, MvPolynomial.aeval
      (fun i : ι ↦ (L i (T (j (S y))) + d i) +
        a * (L i (T x) + e i)) F = 0 := by
    intro a
    have ha := hF a
    rw [ambient_path_base (T := T) (S := S) (j := j) (x := x) (y := y)
      (L := L) (d := d) (e := e) (a := a)] at ha
    exact ha
  rw [ambient_path_time (Ω := Ω) (T := T) (S := S) (j := j) (x := x)
    (y := y) (L := L) (d := d) (e := e) (c := c)]
  exact regular_path_transfer
    (u := fun i ↦ L i (T (j (S y))) + d i)
    (v := fun i ↦ L i (T x) + e i) (F := F) (hF := hside) (c := c)

end BMSZ.Theory.LeviExtension.CompactBase
