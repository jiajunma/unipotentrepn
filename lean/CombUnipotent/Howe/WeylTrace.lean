import CombUnipotent.Howe.WeylFormula
import CombUnipotent.Annihilator.VermaCentral
import CombUnipotent.Howe.CentralFunctional
import CombUnipotent.Theory.JAMSMatrixRoots

/-! # Cartan moments of finite simple modules on the same enveloping algebra -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I}

namespace Flag.Roots
variable (R : B.Roots) {ν : B.Weight} {M : Fibre D.U}

theorem quotient_scalar (hq : R.IsSimpleQuotient ν M) (z : Subalgebra.center ℂ D.U) :
    M.d z.val = R.canonical.χ ν z • LinearMap.id := by
  obtain ⟨_,v,_,hv,hg⟩ := hq
  have h := hv (R.canonical.on_verma ν z)
  change M.d (z.val - algebraMap ℂ D.U (R.canonical.χ ν z)) v = 0 at h
  rw [map_sub,LinearMap.sub_apply,M.d.commutes,sub_eq_zero] at h
  ext x
  obtain ⟨u,rfl⟩ := hg x
  rw [← mul_apply_eq_comp,← map_mul,← Subalgebra.mem_center_iff.mp z.prop u,
    map_mul,mul_apply_eq_comp,h]
  change M.d u (R.canonical.χ ν z • v) = R.canonical.χ ν z • M.d u v
  rw [map_smul]

theorem trace_on_basis {n : ℕ} {b : Basis (Fin n) ℂ M.V} {v : Fin n → B.Weight}
    (he : B.EigenBasis (M := M) b v) (H : B.h) (d : ℕ) :
    LinearMap.trace ℂ M.V (M.d (D.gen H.val ^ d)) = ∑ i, (v i H)^d := by
  apply Triangular.trace (b := b)
  intro i
  have e : M.d (D.gen H.val ^ d) (b i) = v i H ^ d • b i := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ,map_mul,mul_apply_eq_comp,(B.at_iff _ _ _).mp (he i) H,map_smul,
        ih,smul_smul,pow_succ']
  rw [e,sub_self]
  exact Submodule.zero_mem _

open BMSZ.Theory BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Family

theorem matrix_trace {f : Family} {n : ℕ} {η : (matrixFlag f n).Weight}
    {E : Fibre (matrixData f n).U} (hq : (matrixRoots f n).IsSimpleQuotient η E)
    [FiniteDimensional ℂ E.V] (u : f.U n) :
    LinearMap.trace ℂ E.V (E.d u) =
      CentralTrace.normalized ((matrixRoots f n).canonical.χ η) u * Module.finrank ℂ E.V :=
  CentralTrace.finite_trace _ E.d ((matrixRoots f n).quotient_scalar hq) u

end Flag.Roots

end BMSZ.Counting.Continuation.AV
