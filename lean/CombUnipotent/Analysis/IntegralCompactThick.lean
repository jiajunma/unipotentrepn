import CombUnipotent.Analysis.IntegralCompactRanks

/-! # The weak cycle formula on the entire bounded graded category -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Reduced
open Module
open scoped Classical

open MeasureTheory MvPolynomial QuotientDual
open scoped ComplexConjugate

open BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit OrbitFibre OrbitFibre.Polarized
open BMSZ.Orbit BMSZ.Orbit.MYD _root_.ILS
universe u
variable {V G K : Type*} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : PolarOrbit.Cover G Q} {ρ : K → G} {xs : DualPart}
  {M : Type u} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  {w : K → M →+ M} {v : G → M →+ M} {O : OrbitRanks V xs}

theorem weak_expand (m : ℕ) {I : Ideal (Poly V)} (hI : O.ideal = I) :
    O.weak M m = ∑ j ∈ O.points, Finsupp.single j
      (∑ k ∈ Finset.range m, (finrank ℂ (Fibre (Layer M I k) (O.matrix j)) : ℤ)) := by
  subst I
  rfl

variable [FiniteDimensional ℂ V] {R : Reduced.{u} s xs MarkedCycle}

theorem Forgets.reads (h : R.Forgets O) (hρ : Covers s ρ)
    (hv : (R.associated hρ).valid w) :
    O.reads M (forget ((R.associated hρ).value w)) := by
  obtain ⟨hM,⟨m,hm⟩,v,rfl,d,hd⟩ := valid_iff.mp ((R.domain hρ w).mp hv)
  have ha : ((R.associated hρ).via ρ).valid v := hv
  have hs := preserve d xs
  unfold OrbitRanks.reads
  rw [h.ideal]
  refine ⟨m,hm,fun k _ ↦ ?_,?_⟩
  · have : Module.Finite (Poly V) (power M (output Q xs) k) :=
      Module.Finite.of_fg (IsNoetherian.noetherian _)
    infer_instance
  · change forget (((R.associated hρ).via ρ).value v) = _
    rw [Associated.powers ha hs m hm,map_sum]
    simp only [h.layer hρ d hd ha hs]
    rw [Finset.sum_comm,weak_expand m h.ideal]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    change (∑ k ∈ Finset.range m, Finsupp.singleAddHom j
      (finrank ℂ (Fibre (Layer M (output Q xs) k) (O.matrix j)) : ℤ)) = _
    rw [← map_sum]
    rfl

end BMSZ.Analysis.SectionTen.Moment.Cycle.Reduced
