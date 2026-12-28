import CombUnipotent.Theory.WavefrontKirillovCoordinates

/-! # Conditions for the tangent isomorphism and their verification on the top stratum -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

structure TangentRegular (hp : Isotropic C P) (N : Module.End ℂ (middle C P)) (X : Module.End ℂ V) :
    Prop where
  middle : RealElement hp.adapted.space N
  translate : X ∈ hp.realTranslate N
  vertical : realRadical C P ≤ parabolicImage C P X
  central : ker (orbitDifferential X) ⊓ realLie C ≤ parabolicLie C P

variable {hp : Isotropic C P}
    (hs : RowType C s 0) (hk : 0 < finrank ℂ P)
    (hd : finrank ℂ (middle C P) = ys.sum) (hb : second ys ≤ finrank ℂ P)
    (hN : RealElement hp.adapted.space N) (hn : HasColumns N ys)
    (hx : X ∈ hp.realTranslate N)
    (ht : HasColumns X (induceComplex s (finrank ℂ P) ys))

include hs hk hd hb hN hn hx ht

theorem tangent_regular : TangentRegular hp N X := by
  have hi : X ∈ hp.realInductionSet N := ⟨N,RealOrbit.refl _ _,hx⟩
  have he := parabolic_kernel hs hk hd hb hN hn hi ht
  exact ⟨hN,hx,parabolic_tangent hs hk hd hb hN hn hi ht,he.le.trans inf_le_right⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
