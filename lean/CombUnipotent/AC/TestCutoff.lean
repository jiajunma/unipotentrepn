import CombUnipotent.AC.NilpotentTest
import CombUnipotent.AC.SliceEquivariant
import CombUnipotent.Analysis.IntegralFockCutoff

/-! # Passing arbitrary compact tests from the symbols to the filtration -/

noncomputable section

namespace BMSZ.AC
open Module Orbit Analysis.SectionTen Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit HarishChandra
open scoped Classical

variable {V G X Y : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {s : Cover G Q}

namespace CompactTest

open Covariants
variable {M : HC s X} {F : Layers V X}

omit [FiniteDimensional ℂ V] in
/-- Exhaustion is uniform on the image of any one finite-dimensional test. -/
theorem bounded [FiniteDimensional ℂ Y] (h : Good F M.K) (f : Y →ₗ[ℂ] X) :
    ∃ n, ∀ y, f y ∈ F.space n := by
  let b := finBasis ℂ Y
  choose k hk using fun i ↦ h.exhaustive (f (b i))
  refine ⟨Finset.univ.sup k,fun y ↦ ?_⟩
  rw [← b.sum_repr y,map_sum]
  refine Submodule.sum_mem _ fun i hi ↦ ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (F.mono (Finset.le_sup (f := k) hi) (hk i))

omit [FiniteDimensional ℂ V] in
theorem high (U : Submodule ℂ F.Gr) [FiniteDimensional ℂ U] :
    ∃ k, ∀ n ≥ k, ∀ x ∈ U, probe F n x = 0 := by
  let b := finBasis ℂ U
  choose z hz using fun i ↦ F.lower.mkQ_surjective (b i).val
  choose k hk using fun i ↦ (z i).prop.2
  refine ⟨Finset.univ.sup k,fun n hn x hx ↦ ?_⟩
  have he : (probe F n).comp U.subtype = 0 := by
    apply b.ext
    intro i
    change probe F n (b i).val = 0
    rw [← hz]
    change (F.space n).mkQ ((z i).val (n+1)) = 0
    have hh := (Finset.le_sup (f := k) (Finset.mem_univ i)).trans hn
    rw [hk i _ (by omega),map_zero]
  exact DFunLike.congr_fun he ⟨x,hx⟩

theorem cutoff (h : Good F M.K) (ha : ∀ a, F.act a = M.D (HC.direction Q a))
    (hg : FiniteTypes (Affine.rep (M.compatible h ha))) : FiniteTypes M.K := by
  intro Y _ _ _ τ
  obtain ⟨U,hU,ht⟩ := hg τ
  obtain ⟨k,hk⟩ := high (F := F) U
  refine ⟨F.space k,h.finite k,?_⟩
  intro f hf
  obtain ⟨n,hn⟩ := bounded h f
  induction n with
  | zero => exact fun y ↦ F.mono (Nat.zero_le k) (hn y)
  | succ n ih =>
    by_cases he : n < k
    · exact fun y ↦ F.mono he (hn y)
    apply ih
    let p := (F.term (n+1)).comp (f.codRestrict _ hn)
    have hp (g y) : p (τ g y) = Affine.rep (M.compatible h ha) g (p y) := by
      change F.term (n+1) ⟨_,hn (τ g y)⟩ = h.graded g (F.term (n+1) ⟨_,hn y⟩)
      rw [M.move_class]
      exact congrArg (F.term (n+1)) (Subtype.ext (hf g y))
    intro y
    have hz : probe F n (F.term (n+1) ⟨_,hn y⟩) = 0 :=
      hk n (le_of_not_gt he) _ (ht p hp y)
    rw [probe_term] at hz
    exact (Submodule.Quotient.mk_eq_zero _).mp hz

end CompactTest

end BMSZ.AC
