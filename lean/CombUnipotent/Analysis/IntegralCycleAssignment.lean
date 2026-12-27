import CombUnipotent.Analysis.IntegralCycleIndexed

/-! # An actual compact graded assignment with its weak and fibre formulae -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open scoped Classical

universe u
variable {G K V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {xs : DualPart}
  {L M N : Type u}
  [AddCommGroup L] [Module (Poly V) L]
  [AddCommGroup M] [Module (Poly V) M]
  [AddCommGroup N] [Module (Poly V) N]
  {v : K → L →+ L} {w : K → M →+ M} {t : K → N →+ N}
  {u₀ : G → L →+ L} {u₁ : G → M →+ M} {u₂ : G → N →+ N}
  {ρ : K → G} {I : Ideal (Poly V)}
open BMSZ.Orbit.MYD _root_.ILS
variable {η : G →* ℂ} {O : OrbitRanks V xs}

namespace Indexed
variable (J : Indexed s O) (hη : Normal s η)

def reduced : Reduced.{u} s xs MarkedCycle where
  value d := ∑ i, J.term η d i
  zero d := Finset.sum_eq_zero fun i _ ↦ J.term_zero d i
  pos _ _ _ := Finset.sum_nonneg fun _ _ ↦ signs_pos _ _ _
  add e _ _ _ h₀ h h₂ hi := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ ↦ J.term_add hη e h₀ h h₂ hi i)

include hη in
theorem forgets : (reduced.{u} J hη).Forgets O where
  ideal := J.ideal
  rank := by
    intro M _ _ _ _ _ u d h _
    change forget (∑ i, J.term η d i) = _
    rw [map_sum]
    simp_rw [J.term_forget hη h]
    exact Finset.sum_attach O.points
      (fun j ↦ Finsupp.single j (finrank ℂ (Fibre M (O.matrix j)) : ℤ))

variable (A : Indexed (dualCover s) O)
abbrev enum (O : OrbitRanks V xs) := (Fintype.equivFin O.points).symm

def table (η : G →* ℂ) : OrbitTable.{u,0} s xs MarkedCycle where
  n := Fintype.card O.points
  x j := O.matrix (enum O j)
  in_slice j := A.slice _
  columns j := O.column _ (enum O j).prop
  K j := (A.tests (enum O j)).rows
  incl j := (A.tests (enum O j)).lift
  fixes j l := by
    let T := A.tests (enum O j)
    apply LinearMap.ext
    intro z
    change (s.rep (T.lift l)) (O.matrix (enum O j) ((s.rep (T.lift l)).symm z)) = _
    have h := (T.probe l).commute ((s.rep (T.lift l)).symm z)
    change O.matrix (enum O j) (s.rep (T.lift l) _) = _ at h
    rw [LinearEquiv.apply_symm_apply] at h
    exact h.symm
  weight j := weight (A.tests (enum O j)) η (A.base (enum O j))

omit [FiniteDimensional ℂ V] in
theorem table_term [Module ℂ M] [IsScalarTower ℂ (Poly V) M] (η : G →* ℂ)
    (d : Compatible (dualCover s) u₁) (j) :
    (A.table η).atPoint d j = A.term η d (enum O j) := rfl

theorem formula (hn : Normal (dualCover s) η) (hc : Covers (dualCover s) ρ) :
    (table.{u} A η).Formula (((A.reduced hn).associated hc).via ρ) := by
  apply Reduced.formula
  intro M _ _ _ _ _ u d _ _
  exact Fintype.sum_equiv (enum O).symm (A.term η d) ((A.table η).atPoint d)
    (fun i ↦ congrArg (A.term η d) ((enum O).apply_symm_apply i).symm)

end Indexed

end BMSZ.Analysis.SectionTen.Moment.Cycle
