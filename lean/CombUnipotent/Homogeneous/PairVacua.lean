import CombUnipotent.Homogeneous.PairCovers

/-! # The vacuum identities on the constructed covers of all six classical pairs -/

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

include hd hb

theorem star_vacua (hq : quaternionic b) :
    StarVacuum (pairSource C P b) (pairTarget C P b) := by
  have h := (hb.dual hd).1
  cases b <;> try contradiction
  · have hh : C.d = -1 := h
    constructor
    · exact fun _ ↦ ⟨fun _ ↦ rfl,fun x ↦ zpow_zero (line _ .Cstar x)⟩
    intro he
    norm_num [hh] at he
  have hh : C.d = 1 := h
  constructor
  · intro he
    norm_num [hh] at he
  exact fun _ ↦ ⟨fun x ↦ zpow_zero (line _ .Cstar x),fun _ ↦ rfl⟩

include hw hz

theorem theta_vacua :
    ThetaVacua (pairSource C P b) (pairTarget C P b) b
      (SquareRoot.root C b.dual) (SquareRoot.root P b) := by
  cases b with
  | B => exact Or.inl ⟨.Bplus,rfl,ordinary_vacua (γ := .Bplus) (C := C) (P := P) hw hz⟩
  | D => exact Or.inl ⟨.D,rfl,ordinary_vacua (γ := .D) (C := C) (P := P) hw hz⟩
  | C => exact Or.inl ⟨.C,rfl,ordinary_vacua (γ := .C) (C := C) (P := P) hw hz⟩
  | M => exact Or.inl ⟨.M,rfl,ordinary_vacua (γ := .M) (C := C) (P := P) hw hz⟩
  | Cstar | Dstar =>
    exact Or.inr ⟨rfl,SquareRoot.trivial _ _ (by decide),SquareRoot.trivial _ _ (by decide),
      star_vacua hd hb rfl⟩

theorem source_classical : AC.ClassicalCover (pairSource C P b) :=
  covered_classical rfl (theta_vacua hd hb hw hz).left

theorem target_classical : AC.ClassicalCover (pairTarget C P b) :=
  classical_of_dual (covered_classical rfl (theta_vacua hd hb hw hz).right)

end BMSZ.Homogeneous
