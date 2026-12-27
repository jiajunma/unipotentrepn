import CombUnipotent.Analysis.OpenCellCompactMatrix

/-! # An exhaustion on the intermediate quotient using only its smooth charts -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Induction Induction.Packing Kernel
variable {H Y I : Type*} [TopologicalSpace Y] [T2Space Y]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {pr : H → Y} (P : Bundle pr I V)

/-- Compact smooth scalar multipliers between zero and one. -/
structure Profile (P : Bundle pr I V) (b : Y → ℝ) : Prop where
  range : ∀ y, b y ∈ Set.Icc 0 1
  compact : HasCompactSupport b
  smooth : ∀ i, ContDiff ℝ ∞ (fun t ↦ b (pr (P.lift i t)))

def patch (i : I × V) := scalarBump P i.1 (Bundle.bump i.2)

theorem profile_patch (i : I × V) : Profile P (patch P i) := by
  constructor
  · intro y
    unfold patch scalarBump
    split
    · exact ⟨ContDiffBump.nonneg _,ContDiffBump.le_one _⟩
    · exact ⟨le_rfl,zero_le_one⟩
  · have hc := (show IsCompact (tsupport (Bundle.bump i.2)) from
      (Bundle.bump i.2).hasCompactSupport).image (P.projection i.1)
    apply hc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hc.isClosed
    intro y hy
    change patch P i y ≠ 0 at hy
    by_cases h : y ∈ P.U i.1
    · exact ⟨_,subset_tsupport _ (by simpa [patch,scalarBump,h] using hy :
        Bundle.bump i.2 (P.z i.1 y) ≠ 0),P.target _ _ h⟩
    · simp [patch,scalarBump,h] at hy
  · intro j
    have h := P.local_smooth i.1 (fun _ ↦ 1) (fun _ _ _ ↦ contDiffAt_const)
      (Bundle.β_supported i.2) (Bundle.β_smooth i.2) j
    have e (x : V) : patch P i (pr (P.lift j x)) =
        (P.extend i.1 (fun _ ↦ 1) (Bundle.β i.2) (P.lift j x)).re := by
      simp [patch,scalarBump,Bundle.extend,Bundle.β,apply_ite Complex.re]
    simp_rw [e]
    exact Complex.reCLM.contDiff.comp h

def combine (J : Finset (I × V)) (x : Y) := 1 - ∏ i ∈ J, (1 - patch P i x)

theorem profile_combine (J : Finset (I × V)) : Profile P (combine P J) := by
  constructor
  · intro y
    have h₀ (i) : 0 ≤ 1 - patch P i y :=
      sub_nonneg.mpr ((profile_patch P i).range _).2
    have h₁ (i) : 1 - patch P i y ≤ 1 :=
      sub_le_self _ ((profile_patch P i).range _).1
    exact ⟨sub_nonneg.mpr (Finset.prod_le_one₀ (fun i _ ↦ h₀ i) (fun i _ ↦ h₁ i)),
      sub_le_self _ (Finset.prod_nonneg fun i _ ↦ h₀ i)⟩
  · induction J using Finset.induction_on with
    | empty => rw [show combine P ∅ = 0 by ext; simp [combine]]; exact HasCompactSupport.zero
    | @insert i J hi ih =>
      have he : combine P (insert i J) = combine P J + patch P i - patch P i * combine P J := by
        ext x
        simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply,combine,Finset.prod_insert hi]
        ring
      rw [he]
      exact (ih.add (profile_patch P i).compact).sub ih.mul_left
  · intro j
    exact contDiff_const.sub (contDiff_prod fun i _ ↦
      contDiff_const.sub ((profile_patch P i).smooth j))

theorem profile_compact {D : Set Y} (hD : IsCompact D) :
    ∃ b, Profile P b ∧ ∀ x ∈ D, b x = 1 := by
  let U (i) := interior {y | patch P i y = 1}
  have hc : D ⊆ ⋃ i, U i := by
    intro x _
    obtain ⟨i,hi⟩ := P.cover_bumps x
    refine Set.mem_iUnion.mpr ⟨i,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [hi] with y hy
    by_cases h : y ∈ P.U i.1
    · simpa [patch,scalarBump,h] using
        (show Bundle.bump i.2 (P.z i.1 y) = 1 by
          simpa [Bundle.cutoff,h,Bundle.β] using hy)
    · simp [Bundle.cutoff,h] at hy
  obtain ⟨J,hJ⟩ := hD.elim_finite_subcover U (fun _ ↦ isOpen_interior) hc
  refine ⟨_,profile_combine P J,fun x hx ↦ ?_⟩
  obtain ⟨i,hi,he⟩ := Set.mem_iUnion₂.mp (hJ hx)
  have e : patch P i x = 1 := interior_subset he
  rw [combine,Finset.prod_eq_zero hi (sub_eq_zero.mpr e.symm),sub_zero]

theorem profile_cover [SigmaCompactSpace Y] :
    ∃ b : ℕ → Y → ℝ, (∀ n, Profile P (b n)) ∧ ∀ x, ∀ᶠ n in atTop, b n x = 1 := by
  choose b hb he using fun n ↦ profile_compact P (isCompact_compactCovering Y n)
  refine ⟨b,hb,fun x ↦ ?_⟩
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (show x ∈ ⋃ n, compactCovering Y n by
    rw [iUnion_compactCovering]; trivial)
  exact (eventually_ge_atTop n).mono fun _ h ↦ he _ _ (compactCovering_subset Y h hn)
end Compact
end BMSZ.Analysis.OpenCell
