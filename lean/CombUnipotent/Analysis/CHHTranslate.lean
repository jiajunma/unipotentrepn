import CombUnipotent.Analysis.CHHMatrix

/-! # The translation operator associated to a compact test -/

noncomputable section
namespace BMSZ.Analysis.Positive.CHH
open MeasureTheory Filter Topology
open scoped InnerProductSpace Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {D : Set G} [CompactSpace D] {r : ℕ}
  {f : Fin r → G → ℂ}

def row (D : Set G) (hf : Good f) (i : Fin r) (x : G) : Test D r :=
  fun a b ↦ if a = i then
    ⟨fun g ↦ f b ((g:G)⁻¹*x), (hf b).1.comp (by fun_prop)⟩ else 0

theorem row_continuous (D : Set G) (hf : Good f) (i : Fin r) : Continuous (row D hf i) := by
  refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
  by_cases h : a = i
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    simp only [row,ite_eq_left h,ContinuousMap.coe_mk]
    exact (hf b).1.comp (by fun_prop)
  · simpa only [row, ite_eq_right h] using
      (continuous_const (X := G) (y := (0 : C(D,ℂ))))

omit [CompactSpace D] in
theorem row_support (D : Set G) (hf : Good f) (i : Fin r)
    {S : Set G} (h : ∀ j, Function.support (f j) ⊆ S) :
    Function.support (row D hf i) ⊆ D * S := by
  intro x hx
  by_contra hn
  apply hx
  ext a b g
  have h0 : f b ((g:G)⁻¹*x) = 0 := by
    by_contra he
    exact hn ⟨g,g.property,_,h b he,mul_inv_cancel_left _ _⟩
  by_cases ha : a = i <;> simp [row,ha,h0]

omit [Group G] [IsTopologicalGroup G] in
theorem Good.compact (hf : Good f) :
    ∃ S : Set G, IsCompact S ∧ ∀ j, Function.support (f j) ⊆ S :=
  ⟨⋃ j, tsupport (f j), isCompact_iUnion fun j ↦ (hf j).2,
    fun j ↦ (subset_tsupport _).trans (Set.subset_iUnion (fun i ↦ tsupport (f i)) j)⟩

theorem row_compact (D : Set G) [CompactSpace D] (hf : Good f) (i : Fin r) :
    HasCompactSupport (row D hf i) := by
  obtain ⟨S,hS,h⟩ := hf.compact
  exact HasCompactSupport.of_support_subset_isCompact
    (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace D) |>.mul hS)
    (row_support D hf i h)

def op (L : DualTest D r) (hf : Good f) (i : Fin r) (x : G) : ℂ := L (row D hf i x)

theorem op_support (L : DualTest D r) (hf : Good f) {S : Set G}
    (h : ∀ j, Function.support (f j) ⊆ S) (i : Fin r) :
    Function.support (op L hf i) ⊆ D * S := by
  intro x hx
  apply row_support D hf i h
  intro he
  exact hx (show L (row D hf i x) = 0 by rw [he,map_zero])

theorem op_good (L : DualTest D r) (hf : Good f) : Good (op L hf) := by
  obtain ⟨S,hS,h⟩ := hf.compact
  exact fun i ↦ ⟨L.continuous.comp (row_continuous D hf i),
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace D) |>.mul hS)
      (op_support L hf h i)⟩

def shift (L : DualTest D r) (e : ℝ) (hf : Good f) (i : Fin r) (x : G) : ℂ :=
  op L hf i x + (e:ℂ) * f i x

theorem shift_support (L : DualTest D r) (e : ℝ) (hf : Good f) {S T : Set G}
    (h : ∀ j, Function.support (f j) ⊆ S) (hs : S ⊆ T)
    (hp : ∀ x ∈ D, ∀ y ∈ S, x*y ∈ T) (i : Fin r) :
    Function.support (shift L e hf i) ⊆ T := by
  intro x hx
  by_contra hn
  have h₁ : op L hf i x = 0 := by
    by_contra he
    obtain ⟨a,ha,b,hb,rfl⟩ := op_support L hf h i he
    exact hn (hp a ha b hb)
  have h₂ : f i x = 0 := by
    by_contra he
    exact hn (hs (h i he))
  exact hx (by simp [shift,h₁,h₂])

theorem shift_good (L : DualTest D r) (e : ℝ) (hf : Good f) : Good (shift L e hf) :=
  fun i ↦ ⟨(op_good L hf i).1.add (continuous_const.mul (hf i).1),
    (op_good L hf i).2.add ((hf i).2.smul_left (f := fun _ ↦ (e:ℂ)))⟩

end BMSZ.Analysis.Positive.CHH
