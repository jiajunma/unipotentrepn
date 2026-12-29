import CombUnipotent.AC.Geometric
import CombUnipotent.Analysis.IntegralCycleReflectionGeometric
import CombUnipotent.Analysis.IntegralCycleReflectionUpper

/-! # Compatibility with the marked and weak predictions -/

noncomputable section
namespace BMSZ.AC.Joint
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {s : Cover G Q} {t : Cover H P}
  {xs ys : DualPart}

open Graded Orbit.MYD Orbit.MYD.Theta _root_.ILS

open Fock
variable {ι : Type} [Fintype ι] [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  [SMulCommClass (Poly V) (Poly W) (Pol ι)] [IsScalarTower ℂ (Poly V) (Pol ι)]
  [IsScalarTower ℂ (Poly W) (Pol ι)] [SMulCommClass (Poly V) ℂ (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {M : Type} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly V) M] {v : G → M →+ M} {d : Compatible s v}
  {i : (orbitRanks Q (DualPart.momentDescent xs (finrank ℂ V))).points}
  {j : (orbitRanks P xs).points} {f : W →ₗ[ℂ] V} {u : G} {z : ι → ℂ}

variable {Z : Model s t α β b} {c : Polarized P Q xs α β}
  {L : KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+ KGroup (dualCover t) xs}
  {η : G →* ℂ} {ν : H →* ℂ} {γ : Analysis.Kind}

variable [IsNoetherian (Poly V) M] (hr : ReducedFormula Z c L)
  (ha : d.Algebraic) (hn' : Normal (dualCover t) ν)

include hr ha hn'

/-- On the matching sheet the weak prediction agrees with the rank
of the full prediction, without an admissibility restriction. -/
theorem weak (m : ℕ) :
    Stabilizer.weak (dualCover t) (orbitRanks P xs) (L (allLayers d xs m)) =
      forget ((((orbitRanks_placed P xs).index (dualCover t)).table ν).upper Z.actions c d m) := by
  rw [hr.layers (rational_of_algebraic ha) m]
  exact Stabilizer.weak_upper _ (covers_id _) hn' Z.actions c ha m

/-- Under the line and character hypotheses used by the marked formula
the class is paired with that formula before forgetting the markings. -/
theorem marked (hγ : Realizes P γ) (hn : Normal s η) (hc : Correction s η)
    (hc' : Correction (dualCover t) ν)
    (hv : Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature)
    {r : ℕ} (hf : ∀ n < r, FibreData xs (d.layer (preserves d xs) n)) :
    (L (allLayers d xs r),
      (((orbitRanks_placed P xs).index (dualCover t)).table ν).upper Z.actions c d r) ∈
      Stabilizer.paired (dualCover t) (orbitRanks P xs) γ ν := by
  rw [hr.layers (rational_of_algebraic ha) r]
  exact Stabilizer.pair_upper Z.actions c _ hγ hn hc hn' hc' hv ha hf

end BMSZ.AC.Joint
