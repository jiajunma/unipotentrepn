import CombUnipotent.Annihilator.LocalWeights

/-! # Weight spaces in the twisted kernel and cokernel -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {I : Type} {Y : HighestLabels B I}
variable {a : R.simples} {r : RootLift a} {M : Fibre D.U}


namespace RootComplex
variable (C : RootComplex r Y M) (Z : Standards R Y)

theorem kernel_basis (h : B.WeightBasis M) : B.WeightBasis C.kernel :=
  (r.change_basis h).pull (N := C.kernel) C.first C.injective C.pull

theorem cokernel_basis (h : B.WeightBasis M) : B.WeightBasis C.cokernel :=
  (r.change_basis (r.localization_basis C.data C.onto h)).push
    (N := C.cokernel) C.last C.surjective C.push

include Z in
theorem kernel_discrete (h : B.WeightBasis M) : B.DiscreteWeights C.kernel :=
  (C.kernel_basis h).of_series Z.simple_discrete C.low

include Z in
theorem cokernel_discrete (h : B.WeightBasis M) : B.DiscreteWeights C.cokernel :=
  (C.cokernel_basis h).of_series Z.simple_discrete C.high

include Z in
theorem euler_character (h : B.WeightBasis M) :
    R.character Y C.euler = R.profile C.cokernel - R.profile C.kernel := by
  rw [euler,map_sub,R.series_character (C.cokernel_discrete Z h) C.high,
    R.series_character (C.kernel_discrete Z h) C.low]

end RootComplex
end BMSZ.Counting.Continuation.AV
