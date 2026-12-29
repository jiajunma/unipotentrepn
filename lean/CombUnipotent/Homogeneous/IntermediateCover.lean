import CombUnipotent.Homogeneous.RankConservation
import CombUnipotent.Homogeneous.PairVacua

/-! # Identification of the two intermediate covers in Section 10 -/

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
  {A : AC.Generator s ys} {B : AC.Generator (dualCover t) xs}
  {v : AC.KGroup (dualCover t) xs}
  {L : AC.KGroup s ys →+ AC.KGroup (dualCover t) xs}

open Stabilizer

variable {U K : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] [Group K]
  {R : ClassicalSpace U} {r : Cover K R}
  {zs : DualPart} {l : (orbitRanks R zs).points} {g : U →ₗ[ℂ] W}
  (hd : P.IsHoweDual C)
  (hf : f ∈ AC.incident P C i j) (hg : g ∈ AC.incident R P j l)
  (ho : Function.Surjective f ∨ Function.Surjective g)

variable {M : AC.KGroup (dualCover t) xs →+ AC.KGroup (dualCover r) zs}
  (hL : AC.OnGenerators L) (hM : AC.OnGenerators M)
  (huniq : ∀ k, (AC.incident R P k l).Nonempty → k = j)
  (hsur : ∀ (i : (orbitRanks C ys).points) f, f ∈ AC.incident P C i j →
    Function.Surjective f ∨ Function.Surjective g)

open Stabilizer.SquareRoot Analysis.Symplectic

omit [FiniteDimensional ℂ V] in
theorem cover_eq {s' : Cover G C} (hr : s.rep = s'.rep) (hv : s.vacuum = s'.vacuum) :
    s = s' := by
  cases s
  cases s'
  cases hr
  cases hv
  rfl

theorem dual_cover_power (P : ClassicalSpace W) (b : Analysis.Kind) (e : ℤ) :
    dualCover (SquareRoot.cover P b (-e)) = SquareRoot.cover P b e := by
  refine cover_eq ?_ ?_
  · rfl
  apply MonoidHom.ext
  intro k
  change line P b k⁻¹ ^ (-e) = line P b k ^ e
  have hv : line P b k⁻¹ = (line P b k)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul,inv_mul_cancel,map_one])
  rw [hv,inv_zpow,zpow_neg,inv_inv]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ U] in
theorem middle_cover (P : ClassicalSpace W) (b : Analysis.Kind) {κ : ℕ}
    (he : R.gradingSignature = C.gradingSignature + (κ,κ)) :
    dualCover (pairTarget C P b.dual) = pairSource P R b := by
  have h : (R.gradingSignature.1 : ℤ) - R.gradingSignature.2 =
      (C.gradingSignature.1 : ℤ) - C.gradingSignature.2 := by
    rw [he]
    simp only [Prod.fst_add,Prod.snd_add,Nat.cast_add]
    abel
  rw [pairTarget,pairSource,h,dual_cover_power]

end BMSZ.Homogeneous
