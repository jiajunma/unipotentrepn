import CombUnipotent.Homogeneous.DataCover
import CombUnipotent.Homogeneous.ThetaVacua

/-! # The two geometric covers in a single step of (4.22) -/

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



open Stabilizer Stabilizer.SquareRoot
open Analysis.Symplectic
variable (hd : P.IsHoweDual C) (hb : Realizes P b)
  (hw : Analysis.RootDensity.Valid b.dual C.gradingSignature.1 C.gradingSignature.2)
  (hz : Analysis.RootDensity.Valid b P.gradingSignature.1 P.gradingSignature.2)

/-- The power of the determinant on the source, determined by the target. -/
abbrev pairSource (C : ClassicalSpace V) (P : ClassicalSpace W) (b : Analysis.Kind) :=
  SquareRoot.cover C b.dual
    (Two.exponent b.dual ((P.gradingSignature.1 : ℤ) - P.gradingSignature.2))

/-- Use the negative of the exponent on the target, as in correction A02. -/
abbrev pairTarget (C : ClassicalSpace V) (P : ClassicalSpace W) (b : Analysis.Kind) :=
  SquareRoot.cover P b
    (-Two.exponent b ((C.gradingSignature.1 : ℤ) - C.gradingSignature.2))

theorem ordinary_vacua
    (hw : Analysis.RootDensity.Valid (ordinary γ).dual C.gradingSignature.1 C.gradingSignature.2)
    (hz : Analysis.RootDensity.Valid (ordinary γ) P.gradingSignature.1 P.gradingSignature.2) :
    Vacuum (pairSource C P (ordinary γ)) (pairTarget C P (ordinary γ)) γ
      C.gradingSignature P.gradingSignature (SquareRoot.root C (ordinary γ).dual)
      (SquareRoot.root P (ordinary γ)) := by
  constructor
  · cases γ <;> intro x
    · exact ⟨rfl,SquareRoot.square _ .M rfl x⟩
    · exact ⟨rfl,SquareRoot.square _ .M rfl x⟩
    · exact ⟨zpow_zero (line _ .D x),DFunLike.congr_fun (SquareRoot.trivial _ .D (by decide)) x⟩
    · exact ⟨rfl,DFunLike.congr_fun (SquareRoot.trivial _ .C (by decide)) x⟩
    exact ⟨zpow_zero (line _ .B x),DFunLike.congr_fun (SquareRoot.trivial _ .B (by decide)) x⟩
  · cases γ <;> intro x
    · exact ⟨zpow_zero (line _ .B x),DFunLike.congr_fun (SquareRoot.trivial _ .B (by decide)) x⟩
    · exact ⟨zpow_zero (line _ .B x),DFunLike.congr_fun (SquareRoot.trivial _ .B (by decide)) x⟩
    · exact ⟨rfl,DFunLike.congr_fun (SquareRoot.trivial _ .C (by decide)) x⟩
    · exact ⟨zpow_zero (line _ .D x),DFunLike.congr_fun (SquareRoot.trivial _ .D (by decide)) x⟩
    exact ⟨rfl,SquareRoot.square _ .M rfl x⟩
  · rintro rfl
    change (_ + _) % 2 = 1 at hw
    omega
  rintro (rfl|rfl) <;> change (_ + _) % 2 = 1 at hz <;> omega

end BMSZ.Homogeneous
