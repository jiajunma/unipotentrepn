import CombUnipotent.Analysis.IntegralPolarLayers

/-! # Finitely many effective variables in the redundant coordinate ring -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
open Module MvPolynomial
open scoped Classical TensorProduct

variable {V M κ : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module (Poly V) M] [Fintype κ]

theorem noetherian_of_symbols [Module.Finite (Poly V) M] (a : κ → Coordinate V)
    (h : ∀ i : Coordinate V, ∃ p : MvPolynomial κ ℂ,
      ∀ x : M, (X i : Poly V) • x = rename a p • x) : IsNoetherian (Poly V) M := by
  have he (q : Poly V) : ∃ p : MvPolynomial κ ℂ, ∀ x : M, q • x = rename a p • x := by
    induction q using MvPolynomial.induction_on with
    | C c => exact ⟨C c,fun _ ↦ by rw [rename_C]⟩
    | add p q hp hq =>
      obtain ⟨r,hr⟩ := hp
      obtain ⟨s,hs⟩ := hq
      exact ⟨r+s,fun x ↦ by rw [add_smul,hr,hs,map_add,add_smul]⟩
    | mul_X p i hp =>
      obtain ⟨r,hr⟩ := hp
      obtain ⟨s,hs⟩ := h i
      exact ⟨r*s,fun x ↦ by rw [mul_smul,hr,hs,map_mul,mul_smul]⟩
  let _ := (rename (R := ℂ) a).toRingHom.toAlgebra
  let _ : Module (MvPolynomial κ ℂ) M := Module.compHom M (rename (R := ℂ) a).toRingHom
  have : IsScalarTower (MvPolynomial κ ℂ) (Poly V) M := IsScalarTower.of_compHom _ _ _
  obtain ⟨n,g,hg⟩ := Module.Finite.exists_fin (R := Poly V) (M := M)
  have hf : Module.Finite (MvPolynomial κ ℂ) M := by
    refine ⟨Submodule.fg_def.mpr ⟨Set.range g,Set.finite_range g,eq_top_iff.mpr ?_⟩⟩
    intro x _
    obtain ⟨r,hr⟩ := (Submodule.mem_span_range_iff_exists_fun (Poly V)).mp
      (show x ∈ Submodule.span (Poly V) (Set.range g) by rw [hg]; trivial)
    choose p hp using fun i ↦ he (r i)
    exact (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨p,
      (Finset.sum_congr rfl (fun i _ ↦ (hp i (g i)).symm)).trans hr⟩
  exact isNoetherian_of_tower (MvPolynomial κ ℂ) inferInstance

theorem finite_selection {F : Type*} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (q : Coordinate V → F) :
    ∃ (n : ℕ) (a : Fin n → Coordinate V), ∀ i,
      ∃ r : Fin n → ℂ, ∑ j, r j • q (a j) = q i := by
  obtain ⟨s,hs,h⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp
    (IsNoetherian.noetherian (Submodule.span ℂ (Set.range q)))
  let e := (Fintype.equivFin (↥s)).symm
  choose a ha using fun j ↦ hs (e j).prop
  refine ⟨_,a,fun i ↦ ?_⟩
  have he : Set.range (fun j ↦ q (a j)) = (s : Set F) := by
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      change q (a j) ∈ s
      rw [ha]; exact (e j).prop
    intro hx
    obtain ⟨j,hj⟩ := e.surjective ⟨x,hx⟩
    exact ⟨j,(ha j).trans (congrArg Subtype.val hj)⟩
  apply (Submodule.mem_span_range_iff_exists_fun ℂ (v := fun j ↦ q (a j))).mp
  rw [he,← h]
  exact Submodule.subset_span (Set.mem_range_self i)

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
