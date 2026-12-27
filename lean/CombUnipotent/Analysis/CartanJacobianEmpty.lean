import CombUnipotent.Analysis.CartanJacobianRadial

/-!
# Empty root systems and the signed chamber in type D

Without positive roots there is no need for an angular atlas. A proper
coordinate admitting every translation suffices. This includes arbitrary
compact groups and allows disconnected compact factors over a line.
-/

noncomputable section
namespace BMSZ.Analysis.Polar

open Real MeasureTheory Set RootDensity
open scoped ENNReal NNReal

variable (R : Signature)

theorem split_of_empty [IsEmpty R.Positive] :
    R.rank = 0 ∨ R.kind = .D ∧ R.p = R.q := by
  by_cases h : R.rank = 0
  · exact Or.inl h
  let i : Fin R.rank := ⟨0,Nat.pos_of_ne_zero h⟩
  have hs : R.short = 0 := by
    by_contra h'
    exact isEmptyElim (show R.Positive from ⟨i,.inr (.inl ⟨0,Nat.pos_of_ne_zero h'⟩)⟩)
  have hl : R.long = 0 := by
    by_contra h'
    exact isEmptyElim (show R.Positive from ⟨i,.inr (.inr ⟨0,Nat.pos_of_ne_zero h'⟩)⟩)
  have hv := R.valid
  cases e : R.kind <;> simp [Signature.short,Signature.long,Valid,e] at hv hs hl ⊢ <;> omega

theorem chamber_of_empty [IsEmpty R.Positive] : R.chamber = univ := by
  refine eq_univ_of_forall fun t ↦ ⟨?_,?_⟩
  · intro i j hij
    have hp : 0 < R.pair := by cases e : R.kind <;> simp [Signature.pair,e]
    exact isEmptyElim (show R.Positive from
      ⟨i,.inl ⟨⟨j,Finset.mem_Ioi.mpr hij⟩,true,⟨0,hp⟩⟩⟩)
  · intro i
    rcases split_of_empty R with h | h
    · exact False.elim (by have := i.isLt; omega)
    · exact Or.inr h

theorem rootless [IsEmpty R.Positive] (x : Coord R.rank) : R.rootProd sinh x = 1 := by
  rw [← R.prod_rootVal]
  simp

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (dg : Measure G) [dg.IsHaarMeasure]

def translated [IsEmpty R.Positive] (t : G → Coord R.rank) (ht : Continuous t)
    (hp : ∀ S, IsCompact S → IsCompact (t ⁻¹' S))
    (hs : ∀ v, ∃ g : G, ∀ x, t (g * x) = v + t x) : Symplectic.Formula R t dg := by
  have surj : Function.Surjective t := by
    intro v
    obtain ⟨g,hg⟩ := hs (v - t 1)
    exact ⟨g * 1,by rw [hg,sub_add_cancel]⟩
  have : (dg.map t).IsAddHaarMeasure := {
    lt_top_of_isCompact := fun S hS ↦ by
      rw [Measure.map_apply ht.measurable hS.measurableSet]
      exact (hp _ hS).measure_lt_top
    map_add_left_eq_self := fun v ↦ by
      obtain ⟨g,hg⟩ := hs v
      rw [Measure.map_map (show Measurable (v + ·) by fun_prop) ht.measurable,
        show (v + ·) ∘ t = t ∘ (g * ·) from funext fun x ↦ (hg x).symm,
        ← Measure.map_map ht.measurable (show Measurable (g * ·) by fun_prop),
        map_mul_left_eq_self]
    open_pos := fun U hu hne ↦ by
      rw [Measure.map_apply ht.measurable hu.measurableSet]
      exact (hu.preimage ht).measure_pos dg (hne.preimage surj) |>.ne' }
  let c := (dg.map t).addHaarScalarFactor volume
  have h : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  refine ⟨univ,by rw [chamber_of_empty],MeasurableSet.univ,c,by exact_mod_cast h,?_⟩
  intro f hf _
  have he : dg.map t = c • volume := Measure.isAddLeftInvariant_eq_smul _ _
  rw [← lintegral_map hf.ennreal_ofReal ht.measurable, he,lintegral_smul_measure]
  change (c : ℝ≥0∞) * _ = _
  rw [← lintegral_const_mul (c : ℝ≥0∞) hf.ennreal_ofReal]
  refine lintegral_congr fun x ↦ ?_
  simp only [Signature.restricted,indicator_univ,rootless,mul_one]
  rw [mul_comm (f x),ENNReal.ofReal_mul c.coe_nonneg,ENNReal.ofReal_coe_nnreal]

def compact [CompactSpace G] (hz : R.rank = 0) (t : G → Coord R.rank) :
    Symplectic.Formula R t dg := by
  have : IsEmpty (Fin R.rank) := by rw [hz]; infer_instance
  have : IsEmpty R.Positive := inferInstance
  have ht : Continuous t := continuous_of_const fun _ _ ↦ Subsingleton.elim _ _
  exact translated R dg t ht (fun S h ↦ (h.isClosed.preimage ht).isCompact)
    (fun _ ↦ ⟨1,fun _ ↦ Subsingleton.elim _ _⟩)

end BMSZ.Analysis.Polar
