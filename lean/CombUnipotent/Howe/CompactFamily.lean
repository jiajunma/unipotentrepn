import CombUnipotent.Theory.InducedUnitaryHilbert

/-!
# A finite separating family of Hilbert space realizations

The inner products are invariant separately. Their sum gives a
continuous positive form on the original topological representation.
-/

noncomputable section
namespace BMSZ.Howe.CompactSource
open Theory Orbit
open scoped InnerProductSpace

variable {G : Type} [Group G] {X : Action G}
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  {ι : Type} [Fintype ι] (r : ι → X.V →L[ℂ] U)

def familyForm : Hermitian X.V where
  B x y := ∑ i, ⟪r i y,r i x⟫_ℂ
  add x y z := by simp only [map_add,inner_add_right,Finset.sum_add_distrib]
  smul c x y := by simp only [map_smul,inner_smul_right,Finset.mul_sum]
  herm x y := by simp only [map_sum,inner_conj_symm]

theorem family_val (x : X.V) : (familyForm (X := X) r).val x = ∑ i, ‖r i x‖ ^ 2 := by
  simp only [Hermitian.val,familyForm,Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem family_unitary (hi : ∀ i g x y, ⟪r i (X.act g x),r i (X.act g y)⟫_ℂ =
    ⟪r i x,r i y⟫_ℂ) (h : ∀ x, (∀ i, r i x = 0) → x = 0) :
    UnitaryLift.Unitarizable X := by
  refine ⟨familyForm (X := X) r,?_,?_,?_⟩
  · exact continuous_finsetSum _ fun i _ ↦
      ((r i).continuous.comp continuous_snd).inner ((r i).continuous.comp continuous_fst)
  · intro x _ hx
    rw [one_mul,family_val]
    obtain ⟨i,hi⟩ := not_forall.mp (mt (h x) hx)
    exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨i,Finset.mem_univ i,
      pow_pos (norm_pos_iff.mpr hi) _⟩
  · intro g x y
    exact Finset.sum_congr rfl fun i _ ↦ hi i g y x

end BMSZ.Howe.CompactSource
