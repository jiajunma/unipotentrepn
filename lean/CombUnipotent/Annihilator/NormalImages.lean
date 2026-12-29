import CombUnipotent.Annihilator.LeadingRelations

/-!
# Bounding images of polynomial spaces

Use the order and the code of MixedBoundNormalOrder and MixedBoundNormalCodes.
The linear map need only vanish on the ideal. Its full kernel may
fail to be closed under multiplication.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.NormalImages
open Module MvPolynomial BMSZ.Theory.MixedBound
open scoped Classical

variable {r d N n : ℕ} (J : Ideal (MvPolynomial (Fin r) ℂ))

variable {V : Type} [AddCommGroup V] [Module ℂ V] (F : MvPolynomial (Fin r) ℂ →ₗ[ℂ] V)
    (kills : ∀ p ∈ J, F p = 0)

theorem shifted_term (x y : Fin r →₀ ℕ) (c : ℂ) :
    F (monomial x 1 * monomial y c) =
      c • F (monomial (x+y) 1) := by
  rw [monomial_mul_monomial,one_mul,← map_smul,← map_smul,smul_eq_mul,mul_one]

include kills in
theorem eliminate_add (U : Submodule ℂ (V))
    (m x : Fin r →₀ ℕ) (hm : Leading J m)
    (h : ∀ y, priority y < priority (x+m) → F (monomial y 1) ∈ U) :
    F (monomial (x+m) 1) ∈ U := by
  obtain ⟨p,hp,hm,hp'⟩ := hm
  have he : F (monomial x 1 * p) = 0 :=
    kills _ (J.mul_mem_left _ hp)
  rw [p.as_sum,Finset.mul_sum,map_sum,← Finset.add_sum_erase _ _ hm,
    shifted_term F,add_eq_zero_iff_eq_neg] at he
  have ht : p.coeff m • F (monomial (x+m) 1) ∈ U := by
    rw [he]
    apply U.neg_mem
    apply U.sum_mem
    intro y hy
    obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
    rw [shifted_term F]
    apply U.smul_mem
    apply h
    exact priority_shift x ((hp' y hy).lt_of_ne (fun h ↦ hne (priority_injective h)))
  exact (U.smul_mem_iff (mem_support_iff.mp hm)).mp ht

include kills in
theorem eliminate (U : Submodule ℂ (V))
    (m z : Fin r →₀ ℕ) (hm : Leading J m) (hz : m ≤ z)
    (h : ∀ y, priority y < priority z → F (monomial y 1) ∈ U) :
    F (monomial z 1) ∈ U := by
  have he := eliminate_add J F kills U m (z-m) hm
  rw [tsub_add_cancel_of_le hz] at he
  exact he h

def value (t : Code r d N n) : V := F (monomial (decoded t) 1)

def pieces (n : ℕ) : Submodule ℂ V :=
  Submodule.span ℂ {v | ∃ m : Fin r →₀ ℕ, Finsupp.degree m ≤ n ∧ F (monomial m 1) = v}

include kills in
theorem generated {N : ℕ}
    (hn : ∀ s : Fin (d+1) ↪ Fin r,
      ∃ m : Fin r →₀ ℕ, Leading J m ∧ (∀ i ∉ Set.range s, m i = 0) ∧
        Finsupp.degree m ≤ N) (n : ℕ) :
    pieces F n ≤ Submodule.span ℂ (Set.range (value F (d := d) (N := N) (n := n))) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨z,hz,rfl⟩
  refine bounded_induction n (fun m ↦ F (monomial m 1) ∈
    Submodule.span ℂ (Set.range (value F (d := d) (N := N) (n := n)))) ?_ z hz
  intro m hm ih
  by_cases hc : Fintype.card (Large N m) ≤ d
  · obtain ⟨c,rfl⟩ := encodable m hm hc
    exact Submodule.subset_span ⟨c,rfl⟩
  obtain ⟨s,hs⟩ := large_embedding m (lt_of_not_ge hc)
  obtain ⟨u,hu,hu',hu''⟩ := hn s
  apply eliminate J F kills _ u m hu _ ih
  intro i
  by_cases hi : i ∈ Set.range s
  · exact (Finsupp.le_degree i u).trans (hu''.trans (hs i hi).le)
  rw [hu' i hi]
  exact Nat.zero_le _

theorem uniform (h : Restricted J d) :
    ∃ C : ℕ, ∀ (F : MvPolynomial (Fin r) ℂ →ₗ[ℂ] V), (∀ p ∈ J, F p = 0) →
      ∀ n (S : Submodule ℂ V), S ≤ pieces F n → finrank ℂ S ≤ C*(n+1)^d := by
  obtain ⟨N,hn⟩ := threshold J h
  refine ⟨Fintype.card (Labels r d N),fun F kills n S hs ↦ ?_⟩
  let f : Code r d N n → V := value F
  have : Module.Finite ℂ (Submodule.span ℂ (Set.range f)) :=
    Module.Finite.span_of_finite ℂ (Set.finite_range f)
  apply (Submodule.finrank_mono (hs.trans (generated J F kills hn n))).trans
  apply (finrank_span_le_card (Set.range f)).trans
  rw [Set.toFinset_card]
  apply (Fintype.card_range_le f).trans
  simp only [Code,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,le_refl]

end BMSZ.Counting.Continuation.AV.NormalImages
