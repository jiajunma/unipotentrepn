import CombUnipotent.Cartans.RealMatrixPacketCoset

/-! # Transporting the standard coset basis to a coherent module -/

noncomputable section

namespace BMSZ.Counting.Cartans.OrbitTable
open Module Representation
open scoped Classical ComplexConjugate Real

open DirectSum

private theorem sum_basis_apply {I : Type} [DecidableEq I] {M η : I → Type}
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    (b : ∀ i, Basis (η i) ℂ (M i)) (i : I) (x : η i) :
    DFinsupp.basis b ⟨i,x⟩ = lof ℂ I M i (b i x) := by
  apply Basis.apply_eq_iff.mpr
  ext ⟨j,y⟩
  change (b j).repr ((lof ℂ I M i (b i x)) j) y = _
  by_cases h : i = j
  · subst j
    simp [Finsupp.single_apply_left sigma_mk_injective]
  · simp [← DirectSum.single_eq_lof, h]

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  (T : OrbitTable G) (ρ : Representation ℂ G V)

abbrev SumSpace := ⨁ c : T.C, (T.row c).line.Summand

def sumBasis : Basis T.Space ℂ T.SumSpace :=
  DFinsupp.basis (fun c : T.C ↦ (T.row c).line.cosetBasis)

theorem sum_basis_apply_row (c : T.C) (x : (T.row c).line.Points) :
    T.sumBasis ⟨c,x⟩ =
      lof ℂ T.C (fun i ↦ (T.row i).line.Summand) c ((T.row c).line.cosetBasis x) :=
  sum_basis_apply (fun i : T.C ↦ (T.row i).line.cosetBasis) c x

theorem sum_basis_action (w : T.ambient) (x : T.Space) :
    ∃ c : ℂ, T.standardModule w (T.sumBasis x) =
      c • T.sumBasis (PointsOf.move T.fullRow w x) ∧
      ∀ a : T.stab x.1, (T.row x.1).line.Returns x.2 w a → c = T.sign x.1 a := by
  obtain ⟨i,x⟩ := x
  obtain ⟨c,hc,ha⟩ := (T.row i).line.induced_basis_action w x
  refine ⟨c, ?_, ha⟩
  change lmap (fun i : T.C ↦ (T.row i).line.induced w) (T.sumBasis ⟨i,x⟩) =
    c • T.sumBasis ⟨i,(T.row i).line.move w x⟩
  erw [T.sum_basis_apply_row i x, T.sum_basis_apply_row, lmap_lof, hc, map_smul]

theorem basis_of_module (h : T.IntegralModule ρ) : T.MonomialBasis ρ := by
  obtain ⟨e⟩ := h
  refine ⟨T.sumBasis.map e.symm.toLinearEquiv, fun g x ↦ ?_⟩
  obtain ⟨c,hc,ha⟩ := T.sum_basis_action (T.incl g) x
  refine ⟨c, ?_, ha⟩
  rw [Basis.map_apply, Basis.map_apply, ← map_smul, ← hc]
  exact (LinearMap.congr_fun (e.symm.1.2 g) _).symm

theorem standard_iff_monomial_basis [FiniteDimensional ℂ V] :
    T.Standard ρ ↔ T.MonomialBasis ρ :=
  ⟨fun h ↦ T.basis_of_module ρ ((T.standard_iff_integral_module ρ).mp h),
    T.standard_of_basis ρ⟩

end BMSZ.Counting.Cartans.OrbitTable
