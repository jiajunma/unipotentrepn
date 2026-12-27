import CombUnipotent.Analysis.CHHMatrix

/-! # Replacing a separating functional by a Hermitian one -/

noncomputable section
namespace BMSZ.Analysis.Positive.CHH
open MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {D : Set G} [CompactSpace D] {r : ℕ}
  {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] {τ : Action G Q}

variable (hD : Symmetric D) (L : DualTest D r)

def adjointTest (hD : Symmetric D) (M : Test D r) : Test D r :=
  fun i j ↦ ⟨fun g ↦ star (M j i ⟨(g:G)⁻¹,hD _ g.property⟩),
    ((M j i).continuous.comp
      (continuous_subtypeVal.inv.subtype_mk (fun g ↦ hD _ g.property))).star⟩

omit [CompactSpace D] in
theorem adjoint_eq {M N : Test D r}
    (h : ∀ i j (g k : D), (g:G)⁻¹ = k → M i j g = star (N j i k)) :
    adjointTest hD N = M ∧ adjointTest hD M = N := by
  constructor
  · ext i j g
    exact (h _ _ _ _ rfl).symm
  · ext i j g
    have e := h j i ⟨(g:G)⁻¹,hD _ g.property⟩ g (inv_inv g.val)
    change star (M j i _) = _
    rw [e,star_star]

def symmetrize (hD : Symmetric D) (L : DualTest D r) : DualTest D r where
  toFun M := L M + star (L (adjointTest hD M))
  map_add' M N := by
    have e : adjointTest hD (M+N) = adjointTest hD M + adjointTest hD N := by
      ext i j g
      simp [adjointTest]
    rw [e,map_add,map_add,star_add]
    abel
  map_smul' z M := by
    have e : adjointTest hD (z • M) = star z • adjointTest hD M := by
      ext i j g
      simp [adjointTest]
    rw [e,map_smul,map_smul]
    simp [smul_eq_mul,mul_add]
  cont := by
    have hc : Continuous (adjointTest (r := r) hD) := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      simp only [adjointTest,ContinuousMap.coe_mk]
      fun_prop
    exact L.continuous.add (L.continuous.comp hc).star

theorem symmetrize_hermitian : Hermitian (symmetrize hD L) := by
  intro M N h
  obtain ⟨h₁,h₂⟩ := adjoint_eq hD h
  change L M + star (L (adjointTest hD M)) = star (L N + star (L (adjointTest hD N)))
  rw [h₁,h₂,star_add,star_star,add_comm]

theorem symmetrize_self (M : Test D r)
    (h : ∀ i j (g k : D), (g:G)⁻¹ = k → M i j g = star (M j i k)) :
    (symmetrize hD L M).re = 2 * (L M).re := by
  change (L M + star (L (adjointTest hD M))).re = _
  rw [(adjoint_eq hD h).1,Complex.add_re,Complex.star_def,Complex.conj_re,two_mul]

end BMSZ.Analysis.Positive.CHH
