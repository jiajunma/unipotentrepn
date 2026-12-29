import CombUnipotent.Analysis.NativeCopies
import CombUnipotent.Analysis.IntegralPolarNoetherian

/-!
# Effective Noetherianity on each compact type

Null-fibre rotations give finite generation of invariant polynomials
over the opposite moment algebra. Use the averaged relations to pass
to type copies, then remove redundant moment coordinates.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.PolynomialMotion

open MeasureTheory MvPolynomial Module OrbitFibre.Covariants OrbitFibre.Polarized
open scoped Classical

variable {K ι W : Type} [Group K] [TopologicalSpace K]
  [CompactSpace K] [IsTopologicalGroup K] [Fintype ι]
  [AddCommGroup W] [Module ℂ W] [Algebra (Poly W) (Pol ι)]
  (r : PolynomialMotion K ι) {S : Submodule ℂ (K → ℂ)} [FiniteDimensional ℂ S] (a : S)
  (hs : ∀ k f, f ∈ S → (fun j ↦ f (j*k)) ∈ S)

include hs in
theorem finite_type (h : MomentAction W ι)
    (hfix : ∀ k (u : Coordinate W), r.op k (creation u) = creation u)
    (hn : r.Rotates W) :
    ∃ F : Submodule (Poly W) (Pol ι), F.FG ∧ ∀ p ∈ r.atKernel a, p ∈ F := by
  let := borel K
  have : BorelSpace K := ⟨rfl⟩
  let dk : Measure K := Measure.haarMeasure ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
  have : IsProbabilityMeasure dk := ⟨Measure.haarMeasure_self⟩
  have hnull : Null (r.reynolds dk) W := by
    intro z hz d hd
    obtain ⟨k,c,hc,he⟩ := hn z hz d hd
    exact ⟨c,hc,fun p hp ↦ by rw [← he,(r.fixed dk _).mp hp k]⟩
  obtain ⟨s, hgen⟩ := (r.reynolds dk).finite hnull h
    (fun u ↦ (r.fixed dk _).mpr (fun k ↦ hfix k u))
  have : IsNoetherian (Pol ι) (S →ₗ[ℂ] Pol ι) := by
    let b := finBasis ℂ S
    let f : (S →ₗ[ℂ] Pol ι) →ₗ[Pol ι] (Fin (finrank ℂ S) → Pol ι) := {
      toFun u i := u (b i)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    exact isNoetherian_of_injective f (fun _ _ h ↦ b.ext fun i ↦ congrFun h i)
  let U := copies S r.op
  obtain ⟨B, hB, hb⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := Pol ι) (U : Set (S →ₗ[ℂ] Pol ι))).mp (IsNoetherian.noetherian _)
  let T := Set.image2 (fun p : Pol ι ↦ fun u : S →ₗ[ℂ] Pol ι ↦ p * u a) (↑s) (↑B)
  let F := Submodule.span (Poly W) T
  refine ⟨F, Submodule.fg_def.mpr ⟨_, s.finite_toSet.image2 _ B.finite_toSet, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hm : x ∈ Submodule.span (Pol ι) (Set.range fun b : B ↦ b.val) := by
    rw [show Set.range (fun b : B ↦ b.val) = (B : Set _) from Subtype.range_coe, ← hb]
    exact Submodule.subset_span hx
  obtain ⟨p, hp⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hm
  change x a ∈ F
  rw [← r.average a hs (fun b ↦ hB b.prop) hx hp dk]
  apply F.sum_mem
  intro b _
  have hv := hgen _ ((r.reynolds dk).fixed (p b))
  generalize (r.reynolds dk).avg (p b) = f at hv ⊢
  induction hv using Submodule.span_induction with
  | mem q hq => exact Submodule.subset_span (Set.mem_image2_of_mem hq b.prop)
  | zero => rw [zero_mul]; exact F.zero_mem
  | add _ _ _ _ hu hv => rw [add_mul]; exact F.add_mem hu hv
  | smul x q _ hu => rw [smul_mul_assoc]; exact F.smul_mem x hu

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ W]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  [IsScalarTower ℂ (Poly W) (Pol ι)]

theorem effective (hβ : algebraMap (Poly W) (Pol ι) = pullback β α)
    (F : Submodule (Poly W) (Pol ι)) (hf : F.FG) : IsNoetherian (Poly W) F := by
  have := Module.Finite.iff_fg.mpr hf
  obtain ⟨n, w, hw⟩ := finite_selection (V := W) id
  apply noetherian_of_expansions w
  intro i
  obtain ⟨p, hp⟩ := hw i
  change ∑ j, p j • w j = i at hp
  have he : algebraMap (Poly W) (Pol ι) (X i) =
      ∑ j, p j • algebraMap (Poly W) (Pol ι) (X (w j)) := by
    rw [hβ]
    apply MvPolynomial.funext
    intro z
    simp only [← aeval_eq_eval, map_sum, map_smul, pullback_eval, ev, eval_X]
    rw [← hp, LinearMap.sum_apply]
    simp
  refine ⟨p, fun q ↦ Subtype.ext ?_⟩
  simp only [Submodule.coe_smul_of_tower, Submodule.coe_sum]
  rw [Algebra.smul_def, he, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mul_assoc, ← Algebra.smul_def]

end BMSZ.Analysis.SectionTen.Moment.Fock.PolynomialMotion
