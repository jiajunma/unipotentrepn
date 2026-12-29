import CombUnipotent.Homogeneous.ReadAtQuotient
import CombUnipotent.Analysis.IntegralMarkTraceCancel

/-! # The two ordinary tests on a joint fibre -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {s : Cover G C} {t : Cover H P}
  {xs ys : DualPart} {b : Analysis.Kind}
  {i : (orbitRanks C ys).points} {j : (orbitRanks P xs).points}
  {f : W →ₗ[ℂ] V}

open Orbit.MYD _root_.ILS
variable {γ : RootType} {E F : ILS} {η : G →* ℂ} {ν : H →* ℂ}
  {a : (source C xs).points}
  {e : Cycle.Datum s ((source C xs).matrix a)}
  {d : Cycle.Datum (dualCover t) ((orbitRanks P xs).matrix j)}
  {v : AC.KGroup (dualCover t) xs}
  {m : MarkedCycle}

variable (hd : P.IsHoweDual C) (hr : DualPart.RegularDescent xs (finrank ℂ V))
  (hv : Stabilizer.VacuumSquares s t C.gradingSignature P.gradingSignature)
  (ht : AC.ClassicalCover t) (hb : Realizes P b)
  (hc : Correction (dualCover t) ν)

variable (ho : Realizes P (ordinary γ))
  (vac : Vacuum s t γ C.gradingSignature P.gradingSignature η ν)
  (hp : Partition (BMSZ.Orbit.orthogonal (ordinary γ)) xs)
  (hxs : xs.sum = finrank ℂ W)

include hd hr ho vac in
/-- The infinitesimal calculation cancels the deleted general linear weight.
The two signed deficits enter independently through compatibility. -/
theorem ordinary_readAt {x : Module.End ℂ W} {y : Module.End ℂ V}
    (hf : f ∈ P.polarization C) (hl : P.momentLeft C f = x) (hu : P.momentRight C f = y)
    (hx : HasColumns x xs) (hy : HasColumns y (DualPart.momentDescent xs (finrank ℂ V)))
    (e : Cycle.Datum s y) (r : Reading s y E η e.action)
    (hE : Fits C y E) (hF : Fits P x F) (he : MYD.Typed (ordinary γ).dual E)
    (ht : MYD.Typed (ordinary γ) F) :
    ReadAt s t ν e.action F f ↔ SYD.Descends F.unmark E.unmark ∧
      MYD.Theta.Compatible γ C.gradingSignature E F := by
  subst x y
  have hb : Below (P.momentRight C f) (DualPart.momentDescent xs (finrank ℂ V)) :=
    fun n ↦ (hy n).le
  have hk := full_image hd hr hx hb
  have hε : P.ε = P.d := by rw [ho.1,ho.2]; cases γ <;> rfl
  have hwt := deleted_cancellation r hd hf hx hb hr ((admissible_iff r vac).mpr e.square) ho.1
  exact readAt_iff r vac hd hf hk hx.nilpotent ho.1 hε hE hF ht he
    (signature_eq (P.momentLeft_mem_p C hd _ hf) hx.nilpotent hF) hwt

end BMSZ.Homogeneous
