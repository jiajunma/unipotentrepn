import CombUnipotent.Specht.TypeAStabilizer

/-! # The column sign constituent of least row moment -/

noncomputable section

namespace BMSZ.Counting.Labels
open Equiv SignedPerm Roots OAI.Saxl Finset
open scoped Classical
variable {P Q : YoungDiagram} {n m : ℕ}

open Module

def colSign (t : Tableau n P) := signC.comp (columnGroup t).subtype
def colSpace (t : Tableau n P) (u : Tableau n Q) :=
  characterSpace (colSign t) ((spechtRep u).comp (columnGroup t).subtype)
def colMult (t : Tableau n P) (u : Tableau n Q) :=
  inducedMultiplicity (columnGroup t).subtype (colSign t) (spechtRep u)

theorem colMult_eq (t : Tableau n P) (u : Tableau n Q) :
    colMult t u = finrank ℂ (colSpace t u) := inducedMultiplicity_eq _ _ _

theorem col_mem (t : Tableau n P) (u : Tableau n Q) (v : Specht u) :
    v ∈ colSpace t u ↔ ∀ g : columnGroup t,
      wordRep _ _ g.val v.val = signC g.val • v.val :=
  ⟨fun h g ↦ congrArg Subtype.val (h g),fun h g ↦ Subtype.ext (h g)⟩

theorem alt (t : Tableau n P) (u : Tableau n Q) {v : Specht u} (hv : v ∈ colSpace t u) :
    columnAlt t v.val = (Nat.card (columnGroup t) : ℂ) • v.val := by
  let := Fintype.ofFinite (columnGroup t)
  simp only [columnAlt,LinearMap.sum_apply,LinearMap.smul_apply,(col_mem t u v).mp hv,
    smul_smul,signC_mul_self,one_smul,sum_const,card_univ,Nat.card_eq_fintype_card,
    Nat.cast_smul_eq_nsmul]

theorem col_line (t u : Tableau n P) :
    colSpace t u = Submodule.span ℂ {show Specht u from ⟨polytabloid t,polytabloid_mem_all u t⟩} := by
  let := Fintype.ofFinite (columnGroup t)
  apply le_antisymm
  · intro v hv
    have hv' := (spechtSub_tableau_independent u t) ▸
      (show v.val ∈ spechtSub u from v.prop)
    have hm := columnAlt_tabloid t (spechtSub_le_tabloidSub t hv')
    rw [alt t u hv] at hm
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hm
    apply Submodule.mem_span_singleton.mpr
    refine ⟨(Nat.card (columnGroup t) : ℂ)⁻¹ * a,Subtype.ext ?_⟩
    change _ • polytabloid t = v.val
    rw [mul_smul,ha,inv_smul_smul₀ (complex_card_ne_zero _)]
  · rw [Submodule.span_singleton_le_iff_mem]
    exact (col_mem t u _).mpr (polytabloid_alternating t)

theorem col_one (t u : Tableau n P) : colMult t u = 1 := by
  rw [colMult_eq,col_line]
  exact finrank_span_singleton (fun h ↦ polytabloid_ne_zero t (congrArg Subtype.val h))

theorem col_transversal (t : Tableau n P) (u : Tableau n Q) (h : 0 < colMult t u) :
    ∃ g : Perm (Fin n), Function.Injective (fun i ↦ ((u (g i)).val.1,(t i).val.2)) := by
  let := Fintype.ofFinite (columnGroup t)
  rw [colMult_eq] at h
  have hnz : ∃ v : colSpace t u, v ≠ 0 := by
    by_contra! hz
    have : Subsingleton (colSpace t u) := ⟨fun a b ↦ (hz a).trans (hz b).symm⟩
    rw [finrank_zero_of_subsingleton] at h
    exact (Nat.lt_irrefl 0 h)
  obtain ⟨v,hv⟩ := hnz
  have hn : v.val.val ≠ 0 := fun e ↦ hv (Subtype.ext (Subtype.ext e))
  have hz : columnAlt t v.val.val ≠ 0 := by
    rw [alt t u v.prop]
    exact smul_ne_zero (complex_card_ne_zero _) hn
  exact mixed_injective_of_columnAlt_ne_zero t u
    (spechtSub_le_tabloidSub u v.val.prop) hz

theorem col_bound (t : Tableau n P) (u : Tableau n Q) (h : 0 < colMult t u) :
    rowMoment P ≤ rowMoment Q ∧ (rowMoment P = rowMoment Q → P = Q) := by
  obtain ⟨g,hg⟩ := col_transversal t u h
  exact ⟨mixed_moment_le t u g hg,shapes_eq_of_mixed t u g hg⟩

theorem truncated_sign (t : Tableau n P) (u : Tableau n Q) :
    (if rowMoment Q = rowMoment P then colMult t u else 0) =
      if Q = P then 1 else 0 := by
  by_cases h : Q = P
  · subst Q; simp [col_one]
  rw [ite_eq_right h]
  split
  · next he =>
    by_contra! hn
    exact h ((col_bound t u (Nat.pos_of_ne_zero hn)).2 he.symm).symm
  rfl

end BMSZ.Counting.Labels
