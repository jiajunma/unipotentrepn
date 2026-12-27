import CombUnipotent.Analysis.QuotientDualReproduce

/-! # Invariant complements in the finite translate spaces -/

noncomputable section
namespace BMSZ.Analysis.QuotientDual
open MeasureTheory
open scoped ComplexConjugate

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (dk : Measure K)
  [IsFiniteMeasure dk] [dk.IsOpenPosMeasure] [dk.IsMulRightInvariant]

def Stable (S : Submodule ℂ (K → ℂ)) : Prop :=
  ∀ t f, f ∈ S → (fun k ↦ f (k*t)) ∈ S

include dk in
theorem complement {S T : Submodule ℂ (K → ℂ)} [FiniteDimensional ℂ S]
    (hc : ∀ f ∈ S, Continuous f) (hs : Stable S)
    (h₀ : T ≠ ⊥) (h : T ≤ S) (ht : Stable T) :
    ∃ R : Submodule ℂ (K → ℂ), R < S ∧ Stable R ∧ T ⊔ R = S := by
  have hi (f g) (hf : f ∈ S) (hg : g ∈ S) :
      Integrable (fun k ↦ conj (f k) * g k) dk :=
    ((hc _ hf).star.mul (hc _ hg)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let R : Submodule ℂ (K → ℂ) := {
    carrier := {f | f ∈ S ∧ ∀ g ∈ T, (∫ k, conj (f k) * g k ∂dk) = 0}
    zero_mem' := ⟨S.zero_mem,by simp⟩
    add_mem' := by
      intro f g hf hg
      refine ⟨S.add_mem hf.1 hg.1,fun w hw ↦ ?_⟩
      simp only [Pi.add_apply,map_add,add_mul,integral_add (hi _ _ hf.1 (h hw))
        (hi _ _ hg.1 (h hw)),hf.2 _ hw,hg.2 _ hw,add_zero]
    smul_mem' := by
      intro c f hf
      refine ⟨S.smul_mem c hf.1,fun g hg ↦ ?_⟩
      simp only [Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,integral_const_mul,
        hf.2 _ hg,mul_zero] }
  have hr : R ≤ S := fun _ hf ↦ hf.1
  refine ⟨R,lt_of_le_of_ne hr ?_,?_,le_antisymm (sup_le h hr) ?_⟩
  · intro he
    apply h₀
    apply T.eq_bot_iff.mpr
    intro f hf
    have hfr : f ∈ R := he.symm ▸ h hf
    exact square_zero dk (hc _ (h hf)) (hfr.2 _ hf)
  · intro a f hf
    refine ⟨hs a f hf.1,fun g hg ↦ ?_⟩
    simpa only [mul_inv_cancel_right] using
      (integral_mul_right_eq_self (μ := dk) (fun k ↦ conj (f k) * g (k*a⁻¹)) a).trans
        (hf.2 _ (ht a⁻¹ g hg))
  · intro f hf
    have : FiniteDimensional ℂ T := Submodule.finiteDimensional_of_le h
    let L : Module.Dual ℂ T := {
      toFun g := ∫ k, conj (f k) * g.val k ∂dk
      map_add' g u := by
        simp only [Submodule.coe_add,Pi.add_apply,mul_add,
          integral_add (hi _ _ hf (h g.property)) (hi _ _ hf (h u.property))]
      map_smul' c g := by
        simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
          mul_left_comm _ c,integral_const_mul] }
    obtain ⟨a,ha,he⟩ := kernel_for dk T (fun g hg ↦ hc _ (h hg)) L
    refine Submodule.mem_sup.mpr ⟨a,ha,f-a,⟨S.sub_mem hf (h ha),fun g hg ↦ ?_⟩,
      add_sub_cancel _ _⟩
    simp only [Pi.sub_apply,map_sub,sub_mul,integral_sub (hi _ _ hf (h hg))
      (hi _ _ (h ha) (h hg))]
    exact sub_eq_zero.mpr (he ⟨g,hg⟩)

end BMSZ.Analysis.QuotientDual
