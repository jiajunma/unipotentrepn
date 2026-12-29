import CombUnipotent.Homogeneous.DoubledCovers

/-! # Existence and detection in the canonical geometric covers -/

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

open SYD
variable {U K : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] [Group K]
  {R : ClassicalSpace U} {r : Cover K R} {zs : DualPart}
  (hd : P.IsHoweDual C) (hb : Realizes P b)
  (hr : R.IsHoweDual P)
  (hG : Good b xs (finrank ℂ V)) (hp : Partition (Orbit.orthogonal b) xs)
  (hn : 2 ≤ xs.sum)
  (hz : R.gradingSignature = C.gradingSignature + eqPair (kappa b xs.sum (finrank ℂ V)))
  {a : (source C xs).points}

open AC.Bundles
variable (hw : xs.sum = finrank ℂ W)
  (hs : AC.ClassicalCover s) (ht : AC.ClassicalCover t) (hu : AC.ClassicalCover r)
  {L₁ : AC.KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+
    AC.KGroup (dualCover t) xs}
  {L₂ : AC.KGroup (dualCover t) xs →+
    AC.KGroup (dualCover r) (doubledOrbit b xs (finrank ℂ V))}
  {D : GroupOf s (DualPart.momentDescent xs (finrank ℂ V)) →ₗ[ℂ] GroupOf (dualCover t) xs}
  {M : GroupOf (dualCover t) xs →ₗ[ℂ] GroupOf (dualCover r) (doubledOrbit b xs (finrank ℂ V))}

open Analysis.RootDensity Stabilizer.SquareRoot Analysis.Symplectic
variable (hv : Valid b.dual C.gradingSignature.1 C.gradingSignature.2)
  (hpv : Valid b P.gradingSignature.1 P.gradingSignature.2)

include hd hb hr hG hp hn hz hw hv hpv in
/-- Existence of the two maps and detection for the canonical pairs, including
the equality of the two presentations of the intermediate cover. -/
theorem double_lifts :
    let s := pairSource C P b
    let t := pairTarget C P b
    let r := pairTarget P R b.dual
    let ys := DualPart.momentDescent xs (finrank ℂ V)
    let zs := doubledOrbit b xs (finrank ℂ V)
    HEq (dualCover t) (pairSource P R b.dual) ∧
    ∃ (D : GroupOf s ys →ₗ[ℂ] GroupOf (dualCover t) xs)
      (M : GroupOf (dualCover t) xs →ₗ[ℂ] GroupOf (dualCover r) zs),
      Geometric s t ys xs D (source_classical hd hb hv hpv) (target_classical hd hb hv hpv) ∧
      Geometric (dualCover t) r xs zs M (dual_classical (target_classical hd hb hv hpv))
        (last_classical hb hr hz hw hv hpv) ∧
      ∀ x ∈ Homogeneous.actual (orbitBundles s ys), ∀ y,
        (classOrder (orbitBundles (dualCover t) xs)).le 0 y →
        (classOrder (orbitBundles (dualCover t) xs)).le y (D x) → y ≠ 0 → M y ≠ 0 := by
  intro s t r ys zs
  have h₁ := source_classical hd hb hv hpv
  have h₂ := target_classical hd hb hv hpv
  have h₃ := last_classical hb hr hz hw hv hpv
  obtain ⟨M,hM,_⟩ := second_geometric hr hG hp hw h₂ h₃
  have hD := orbitLift_geometric hd hG.1 h₁ h₂
  refine ⟨middle_identification hz,_,M,hD,hM,?_⟩
  intro x hx y hy hle hneq
  exact lemma_10_4 hd hb hr hG hp hn hz hw h₁ h₂ h₃ hD hM hx hy hle hneq

end BMSZ.Homogeneous
