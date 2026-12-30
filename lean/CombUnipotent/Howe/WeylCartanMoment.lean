import CombUnipotent.Howe.WeylConvolution

/-! # The finite normalized trace formula, coefficient by coefficient -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I}

namespace Flag.Roots
variable (R : B.Roots)

variable {n : ℕ} [Fintype R.weyl]

def convolution (H : B.h) (d : ℕ) (q : ℕ → ℂ) : ℂ :=
  ∑ k ∈ Finset.range (d+1), (d.choose k : ℂ) * R.altMoment R.rho H (d-k) * q k

theorem convolution_mul (H : B.h) (d : ℕ) (q : ℕ → ℂ) (c : ℂ) :
    R.convolution H d (fun k ↦ q k * c) = R.convolution H d q * c := by
  simp only [convolution,Finset.sum_mul,mul_assoc]

theorem convolution_sum (H : B.h) (d : ℕ) (v : Fin n → B.Weight) :
    R.convolution H d (fun k ↦ ∑ i, v i H ^ k) =
      ∑ i, ∑ w : R.weyl, R.wsign w * (w.val R.rho H + v i H) ^ d := by
  unfold convolution altMoment
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [add_comm (w.val R.rho H) (v i H),add_pow,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem finite_moment {M : Fibre D.U} {ν : B.Weight} (hq : R.IsSimpleQuotient ν M)
    [FiniteDimensional ℂ M.V] (hr : R.RegularWeight ν) (H : B.h) (d : ℕ) :
    R.altMoment ν H d =
      R.convolution H d (fun k ↦ LinearMap.trace ℂ M.V (M.d (D.gen H.val ^ k))) := by
  obtain ⟨m,b,v,_,_,_,he⟩ := R.finite_basis_of_lowered R.lowered
    (δ := ν-R.rho) (M := M) (by rw [sub_add_cancel]; exact hq)
  have h : B.EigenBasis (M := M) b v := fun i ↦ (B.at_iff _ _ _).mpr fun H ↦ he H i
  simp_rw [trace_on_basis h,R.convolution_sum,R.finite_powers hq hr h]

open BMSZ.Theory BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Family

variable {f : Family} [Fintype (matrixRoots f n).weyl] {η : (matrixFlag f n).Weight}

def centralMoment (η : (matrixFlag f n).Weight) (H : (matrixFlag f n).h) (d : ℕ) :=
  CentralTrace.normalized ((matrixRoots f n).canonical.χ η)
    ((matrixData f n).gen H.val ^ d)

theorem finite_normalized {E : Fibre (matrixData f n).U}
    (hq : (matrixRoots f n).IsSimpleQuotient η E)
    [FiniteDimensional ℂ E.V] (hr : (matrixRoots f n).RegularWeight η)
    (H : (matrixFlag f n).h) (d : ℕ) :
    (matrixRoots f n).altMoment η H d =
      (matrixRoots f n).convolution H d (centralMoment η H) * Module.finrank ℂ E.V := by
  rw [(matrixRoots f n).finite_moment hq hr,← convolution_mul]
  exact congrArg ((matrixRoots f n).convolution H d) (funext fun k ↦ matrix_trace hq _)

end Flag.Roots

end BMSZ.Counting.Continuation.AV
