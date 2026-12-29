import CombUnipotent.Symmetric.MarkedCompactUnit

/-! # The unique maximal compact subgroup in the diagonal coordinates of Counting §4.1 -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open scoped ComplexConjugate

variable {n : ℕ} (x : Marked n) (u : Bool)

theorem torus_closed : IsClosed (x.torus u : Set (Fin n → ℂˣ)) := by
  change IsClosed {z : Fin n → ℂˣ | ∀ i, (z (x.partner i) : ℂ) =
    if u then (conj (z i : ℂ))⁻¹ else conj (z i : ℂ)}
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  have hv (j : Fin n) : Continuous (fun z : Fin n → ℂˣ ↦ (z j : ℂ)) :=
    Units.continuous_val.comp (continuous_apply j)
  refine isClosed_eq (hv (x.partner i)) ?_
  have hc : Continuous (fun z : Fin n → ℂˣ ↦ conj (z i : ℂ)) :=
    Complex.continuous_conj.comp (hv i)
  cases u
  · exact hc
  · exact hc.inv₀ (fun _ ↦ by simp)

def valueChar (i : Fin n) : x.torus u →* ℂ where
  toFun z := values z i
  map_one' := rfl
  map_mul' _ _ := rfl

theorem valueChar_continuous (i : Fin n) : Continuous (x.valueChar u i) :=
  Units.continuous_val.comp ((continuous_apply i).comp continuous_subtypeVal)

def circleGroup : Subgroup (x.torus u) where
  carrier := {z | ∀ i, ‖values z i‖ = 1}
  one_mem' _ := norm_one
  mul_mem' {z y} hz hy i := by
    change ‖values z i * values y i‖ = 1
    rw [norm_mul, hz, hy, one_mul]
  inv_mem' {z} hz i := by
    change ‖(((z.val i)⁻¹ : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_inv_eq_inv_val, norm_inv, show ‖(z.val i : ℂ)‖ = 1 from hz i, inv_one]

theorem mem_circleGroup (z : x.torus u) :
    z ∈ x.circleGroup u ↔ ∀ i, ‖values z i‖ = 1 := Iff.rfl

theorem circle_compact : IsCompact (x.circleGroup u : Set (x.torus u)) :=
  (x.torus_closed u).isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_pi_infinite (s := fun _ : Fin n ↦ {z : ℂˣ | ‖(z : ℂ)‖ = 1})
      (fun _ ↦ compact_units))

theorem compact_le_circle {H : Subgroup (x.torus u)}
    (hH : IsCompact (H : Set (x.torus u))) : H ≤ x.circleGroup u :=
  fun _ hz i ↦ compact_character H hH (x.valueChar u i) (x.valueChar_continuous u i) hz

theorem maximal_compact :
    IsGreatest {H : Subgroup (x.torus u) | IsCompact (H : Set (x.torus u))} (x.circleGroup u) :=
  ⟨x.circle_compact u, fun _ hH ↦ x.compact_le_circle u hH⟩

end BMSZ.Counting.Symmetric.Marked
