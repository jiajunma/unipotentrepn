import CombUnipotent.Theory.SiegelSymmetricPivot

/-! # Multiplicity one for symmetric tensor highest polynomials -/

noncomputable section

namespace BMSZ.Theory.SiegelSymmetric
open MvPolynomial
open scoped Classical ComplexConjugate
open GoodIntegral.OscillatorChoice.Rallis
open Fischer
open Fischer.Skew (basic opposite_basic opposite_plus field_basic field_plus
  row field_row opposite_row Entries Joint score score_single score_add
  Lead lead cut exclusion detected advance degree degree_eq scalar combine)

variable {ι : Type} [Fintype ι]

variable [LinearOrder ι] {p q : Entries ι} {m d : Exponents ι} {χ : ι → ℂ}

structure Highest (p : Entries ι) (χ : ι → ℂ) : Prop where
  sym : Symmetric p
  raise : ∀ r t : ι, r < t → field (row r t) p = 0
  weight : ∀ r : ι, field (row r r) p = χ r • p

def Pure (m : Exponents ι) := ∀ x, ¬ Pivot x → m x = 0

theorem pure (h : Highest p χ) (hm : Lead Pivot p m) : Pure m := by
  rintro ⟨i,j⟩ hx
  rcases lt_or_gt_of_ne (show i ≠ j from hx) with hlt|hlt
  · exact (excludes hm h.sym hlt.ne (h.raise i j hlt)).1
  exact (excludes hm h.sym hlt.ne (h.raise j i hlt)).2

omit [LinearOrder ι] in
theorem read_degree (h : Pure m) (i : ι) : degree m i = 2 * m (i,i) := by
  rw [degree,two_mul]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj ↦ h (i,j) (Ne.symm hj))]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj ↦ h (j,i) hj)]

theorem same_lead (h : Highest p χ) (hm : Lead Pivot p m)
    (g : Highest q χ) (hd : Lead Pivot q d) : m = d := by
  ext ⟨i,j⟩
  by_cases he : i = j
  · subst j
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [← read_degree (pure h hm),← read_degree (pure g hd)]
    exact Nat.cast_injective (R := ℂ)
      ((degree_eq hm.1 (h.weight _)).trans (degree_eq hd.1 (g.weight _)).symm)
  rw [pure h hm (i,j) he,pure g hd (i,j) he]

variable   (h : Highest p χ) (g : Highest q χ)

include h g in
theorem subtract (c : ℂ) : Highest (q - c • p) χ := by
  constructor
  · intro i j
    rw [map_sub,map_sub,scalar,scalar,h.sym i j,g.sym i j]
  · intro r t he
    rw [combine,h.raise _ _ he,g.raise _ _ he,smul_zero,sub_zero]
  intro r
  rw [combine,h.weight,g.weight,smul_sub,smul_comm c]

include h g in
theorem unique (hp : p ≠ 0) : ∃ c : ℂ, q = c • p := by
  obtain ⟨m,hm⟩ := lead Pivot hp
  let c := q.coeff m / p.coeff m
  refine ⟨c,sub_eq_zero.mp ?_⟩
  by_contra hn
  obtain ⟨d,hd⟩ := lead Pivot hn
  have he := same_lead h hm (subtract h g c) hd
  apply hd.1
  rw [← he,smul_eq_C_mul]
  simp [c,div_mul_cancel₀ _ hm.1]

end BMSZ.Theory.SiegelSymmetric
