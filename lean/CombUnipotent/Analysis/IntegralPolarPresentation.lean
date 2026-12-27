import CombUnipotent.Analysis.IntegralPolarSection

/-! # Polynomial representatives of sections and separation by a basis -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Regular
open Module MvPolynomial
open scoped Classical TensorProduct

variable {ι M N P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P]

variable {T : Type*} [AddCommGroup T] [Module ℂ T]
  {Z : Set (ι → ℂ)} {f g : (ι → ℂ) → M} {v w : T}
  {η : MvPolynomial ι ℂ →ₗ[ℂ] M →ₗ[ℂ] T}

inductive Presents (η : MvPolynomial ι ℂ →ₗ[ℂ] M →ₗ[ℂ] T) :
    ((ι → ℂ) → M) → T → Prop
  | pure (p : MvPolynomial ι ℂ) (m : M) : Presents η (fun z ↦ eval z p • m) (η p m)
  | add {f g : (ι → ℂ) → M} {v w : T} : Presents η f v → Presents η g w → Presents η (fun z ↦ f z + g z) (v+w)

theorem Expression.presents (η : MvPolynomial ι ℂ →ₗ[ℂ] M →ₗ[ℂ] T) (h : Expression f) :
    ∃ v, Presents η f v := by
  induction h with
  | pure p m => exact ⟨_,.pure p m⟩
  | add _ _ ih ig =>
    obtain ⟨v,hv⟩ := ih
    obtain ⟨w,hw⟩ := ig
    exact ⟨_,hv.add hw⟩

namespace Presents

theorem expression (h : Presents η f v) : Expression f := by
  induction h with
  | pure p m => exact .pure p m
  | add _ _ a b => exact a.add b

theorem neg (h : Presents η f v) : Presents η (fun z ↦ -f z) (-v) := by
  induction h with
  | pure p m => simpa only [map_neg,smul_neg] using pure (η := η) p (-m)
  | add _ _ a b => simpa only [neg_add] using a.add b

theorem sub (h : Presents η f v) (h' : Presents η g w) :
    Presents η (fun z ↦ f z - g z) (v-w) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem expand {κ : Type*} (B : Basis κ ℂ M) (h : Presents η f v) :
    ∃ (s : Finset κ) (p : κ → MvPolynomial ι ℂ), (∀ i z, eval z (p i) = B.coord i (f z)) ∧
      ∀ t : Finset κ, s ⊆ t → v = ∑ i ∈ t, η (p i) (B i) := by
  induction h with
  | pure p m =>
    refine ⟨(B.repr m).support,fun i ↦ C (B.coord i m) * p,?_,?_⟩
    · intro i z
      simp only [map_mul,eval_C,map_smul,smul_eq_mul,mul_comm]
    intro t ht
    have hh := B.linearCombination_repr m
    rw [Finsupp.linearCombination_apply,Finsupp.sum_of_support_subset _ ht _
      (fun i _ ↦ zero_smul ℂ (B i))] at hh
    conv_lhs => rw [← hh]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only
    rw [Jacobian.Cmul,map_smul,map_smul,LinearMap.smul_apply]
    rfl
  | add _ _ hi hj =>
    obtain ⟨s,p,hp,he⟩ := hi
    obtain ⟨t,q,hq,hh⟩ := hj
    refine ⟨s ∪ t,fun i ↦ p i + q i,fun i z ↦ ?_,fun r hr ↦ ?_⟩
    · simp only [map_add,hp,hq]
    rw [he r (Finset.subset_union_left.trans hr),hh r (Finset.subset_union_right.trans hr),
      ← Finset.sum_add_distrib]
    simp only [map_add,LinearMap.add_apply]

theorem zero (h : Presents η f v)
    (hη : ∀ p ∈ vanishingIdeal ℂ Z, ∀ m, η p m = 0) (hf : ∀ z ∈ Z, f z = 0) : v = 0 := by
  let B := Module.Free.chooseBasis ℂ M
  obtain ⟨s,p,hp,he⟩ := h.expand B
  rw [he s le_rfl]
  apply Finset.sum_eq_zero
  intro i _
  apply hη
  apply mem_vanishingIdeal_iff.mpr
  intro z hz
  rw [aeval_eq_eval,hp,hf z hz,map_zero]

theorem unique (h : Presents η f v) (g' : Presents η g w)
    (hη : ∀ p ∈ vanishingIdeal ℂ Z, ∀ m, η p m = 0) (hf : ∀ z ∈ Z, f z = g z) : v = w :=
  sub_eq_zero.mp ((h.sub g').zero hη (fun z hz ↦ sub_eq_zero.mpr (hf z hz)))

end Presents

/-- Polynomial multiplication on representatives respects the tensor quotient. -/
def Balanced (η : MvPolynomial ι ℂ →ₗ[ℂ] M →ₗ[ℂ] T) : Prop :=
  ∀ p, ∃ D : T →+ T, ∀ r m, D (η r m) = η (p*r) m

theorem Presents.multiply (h : Presents η f 0) (hη : Balanced η) (p : MvPolynomial ι ℂ) :
    Presents η (fun z ↦ eval z p • f z) 0 := by
  obtain ⟨D,hD⟩ := hη p
  suffices h : ∀ {f v}, Presents η f v → Presents η (fun z ↦ eval z p • f z) (D v) by
    simpa using h ‹Presents η f 0›
  intro f v hf
  induction hf with
  | pure r m =>
    rw [hD]
    simpa only [map_mul,mul_smul] using (pure (η := η) (p*r) m)
  | add _ _ a b =>
    simp only [smul_add,map_add]
    exact a.add b

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Regular
