import CombUnipotent.Analysis.IntegralGoodFibre

/-! # The numerical ranks in the weak associated cycle -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment
open Module
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (E : Type*) [AddCommGroup E] [Module (Poly V) E]
  {I : Ideal (Poly V)} {x : Module.End ℂ V}

def layerFibre (h : I ≤ (point x).asIdeal) (n : ℕ) :
    Fibre (Layer E I n) x ≃ₗ[Poly V] Fibre (power E I n) x := by
  let S := multiple (power E I n) I
  let T := multiple (power E I n) (point x).asIdeal
  have hst : S ≤ T :=
    Submodule.smul_le.mpr fun _ hc _ hy ↦ Submodule.smul_mem_smul (h hc) hy
  have he : T.map S.mkQ = multiple (Layer E I n) (point x).asIdeal := by
    dsimp only [T,multiple]
    rw [Submodule.map_smul'',(Submodule.map_mkQ_eq_top S ⊤).mpr (sup_top_eq S)]
  exact (Submodule.quotEquivOfEq _ _ he.symm).trans
    (Submodule.quotientQuotientEquivQuotient S T hst)

variable [Module ℂ E] [IsScalarTower ℂ (Poly V) E]

theorem scalar_fibre (f : Poly V) (z : Fibre E x) : f • z = ev x f • z := by
  obtain ⟨y,rfl⟩ := (multiple E (point x).asIdeal).mkQ_surjective z
  rw [← IsScalarTower.algebraMap_smul (Poly V) (ev x f),← sub_eq_zero,← sub_smul,← map_smul]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply Submodule.smul_mem_smul _ (show y ∈ (⊤ : Submodule (Poly V) E) from trivial)
  apply RingHom.mem_ker.mpr
  simp [ev,MvPolynomial.algebraMap_eq]

theorem finite_fibre [Module.Finite (Poly V) E] (x : Module.End ℂ V) :
    FiniteDimensional ℂ (Fibre E x) := by
  obtain ⟨n,a,h⟩ := Module.Finite.exists_fin (R := Poly V) (M := Fibre E x)
  refine ⟨Submodule.fg_def.mpr ⟨Set.range a,Set.finite_range a,eq_top_iff.mpr ?_⟩⟩
  intro z _
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (Poly V)).mp
    (show z ∈ Submodule.span (Poly V) (Set.range a) from by rw [h]; trivial)
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
    ⟨fun j ↦ ev x (c j),Finset.sum_congr rfl fun _ _ ↦ (scalar_fibre E _ _).symm⟩

theorem fibre_rank (h : I ≤ (point x).asIdeal) (n : ℕ) :
    finrank ℂ (Fibre (Layer E I n) x) = finrank ℂ (Fibre (power E I n) x) :=
  ((layerFibre E h n).restrictScalars ℂ).finrank_eq

theorem layer_rank_zero (h : I ≤ (point x).asIdeal)
    (hx : point x ∉ Module.support (Poly V) E) (n : ℕ) :
    finrank ℂ (Fibre (Layer E I n) x) = 0 := by
  rw [fibre_rank E h]
  have := fibre_zero E x (power E I n) hx
  exact Module.finrank_zero_of_subsingleton

end BMSZ.Analysis.SectionTen.Moment
