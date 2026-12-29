import CombUnipotent.Continuation.RetainedWeight
import CombUnipotent.Continuation.Exhaustion

/-! # The complex-group comparison in the reply to the review

Index the second Weyl group by the contragredients of the first.
For the representation induced from the diagonal we prove the
multiplicity of every pair, then compare the two counts.
-/

noncomputable section
namespace BMSZ.Counting.Continuation.RegularDiagonal
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl JInduction
open scoped Classical TensorProduct

variable {G H L : Type} [Group G] [Group H] [Finite G] [Fintype L]
  (S : Resolution G L) (φ : H →* G)

theorem dual_simple (i : L) : (S.action i).dual.IsIrreducible := by
  apply simple_of_end
  let := S.simple i
  have he : finrank ℂ ((S.action i).dual.IntertwiningMap (S.action i).dual) =
      finrank ℂ ((S.action i).IntertwiningMap (S.action i)) := by
    apply Nat.cast_injective (R := ℂ)
    rw [mean_hom,mean_hom]
    refine congrArg mean (funext fun g ↦ ?_)
    rw [char_dual,char_dual,inv_inv,mul_comm]
  exact he.trans (IsIrreducible.finrank_intertwiningMap_self (S.action i))

def duals : Resolution G L where
  rep i := FDRep.of (S.action i).dual
  simple i := dual_simple S i
  regular g := by
    change (∑ i, (S.action i).dual.character 1 * (S.action i).dual.character g) = _
    simp only [char_dual,inv_one]
    simpa only [inv_eq_one] using S.regular_action g⁻¹

abbrev pairs := S.tensor (duals S)

def diagonal (G : Type) [Group G] : G →* G × G :=
  (MonoidHom.id G).prod (MonoidHom.id G)

abbrev regular (G : Type) [Group G] :=
  coind (diagonal G) (characterLine (1 : G →* ℂ))

/-- Reply 08, with both occurrences of the product representation
specified directly on the two factors. -/
def reciprocitySpec (i j : L) : Prop :=
  let Δ := (MonoidHom.id G).prod (MonoidHom.id G)
  let R := coind Δ (characterLine (1 : G →* ℂ))
  finrank ℂ ((outer (S.action i) (S.action j).dual).IntertwiningMap R) =
    finrank ℂ ((S.action j).IntertwiningMap (S.action i))

def fixedSpec [Finite H] (i j : L) : Prop :=
  inducedMultiplicity (φ.prodMap φ) 1 (outer (S.action i) (S.action j).dual) =
    inducedMultiplicity φ 1 (S.action i) * inducedMultiplicity φ 1 (S.action j)

/-- Frobenius reciprocity identifies the diagonal coefficient with the
dimension of a space of intertwiners of the two original labels. -/
theorem pair_hom (i j : L) :
    (pairs S).mult (regular G) (i,j) =
      finrank ℂ ((S.action j).IntertwiningMap (S.action i)) := by
  change finrank ℂ ((outer (S.action i) (S.action j).dual).IntertwiningMap
    (coind (diagonal G) (characterLine (1 : G →* ℂ)))) = _
  rw [hom_symm,coind_hom]
  apply Nat.cast_injective (R := ℂ)
  rw [mean_hom,mean_hom]
  refine congrArg mean (funext fun g ↦ ?_)
  change (outer (S.action i) (S.action j).dual).character (g,g) *
    (characterLine (1 : G →* ℂ)).character g⁻¹ = _
  rw [char_outer,char_dual,line_char,MonoidHom.one_apply,mul_one]

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ (G × G) V}

theorem pair_mult (hr : ρ.character = (regular G).character) (i j : L) :
    (pairs S).mult ρ (i,j) = if i = j then 1 else 0 := by
  have he : (pairs S).mult ρ (i,j) = (pairs S).mult (regular G) (i,j) :=
    hom_same_char _ _ _ hr
  rw [he,pair_hom]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    let := S.simple i
    exact IsIrreducible.finrank_intertwiningMap_self (S.action i)
  rw [ite_eq_right hij]
  by_contra hn
  have hc := (simple_pos (S.simple j) (S.simple i)).mp (Nat.pos_of_ne_zero hn)
  exact hij (distinct_index S hc).symm

theorem pair_weight [Finite H] (i j : L) :
    weight (pairs S) (φ.prodMap φ) (i,j) = weight S φ i * weight S φ j := by
  have ht := (standard S φ i).mult_prod (standard S φ j).contragredient
  rw [(standard S φ j).contragredient_trace.eq] at ht
  exact ht

theorem printed (hr : ρ.character = (regular G).character) (T : Finset (L × L)) :
    (∑ p ∈ T, (pairs S).mult ρ p) = (univ.filter fun i ↦ (i,i) ∈ T).card := by
  have ht : T = univ.filter (fun p ↦ p ∈ T) := by ext; simp
  conv_lhs => rw [ht, sum_filter, Fintype.sum_prod_type]
  rw [card_eq_sum_ones, sum_filter]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · rw [pair_mult S hr, ite_eq_left rfl]
  · intro j _ h
    rw [pair_mult S hr, ite_eq_right (Ne.symm h), ite_self]

theorem weighted [Finite H] (hr : ρ.character = (regular G).character)
    (A : L × L → Prop) :
    (∑ p with A p, (pairs S).mult ρ p * weight (pairs S) (φ.prodMap φ) p) =
      ∑ i with A (i,i), weight S φ i ^ 2 := by
  rw [sum_filter, Fintype.sum_prod_type, sum_filter]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · rw [pair_mult S hr, ite_eq_left rfl, one_mul, pair_weight, pow_two]
  · intro j _ h
    rw [pair_mult S hr, ite_eq_right (Ne.symm h), zero_mul, ite_self]

variable [Finite H] {C X B U W : Type} [Fintype C]
  [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
  [AddCommGroup W] [Module ℂ W] {τ : Representation ℂ (G × G) X}
  {A : L × L → Prop} {T : Finset (L × L)}

theorem count (D : Cut (pairs S) A C ρ τ) (e : Evaluation (τ.comp (φ.prodMap φ)) B U W)
    (h : D.Compatible) (hr : ρ.character = (regular G).character) :
    Nat.card U = ∑ i with A (i,i), weight S φ i ^ 2 :=
  (thm_5_3 D e h).trans (weighted S φ hr A)

omit [Fintype L] in
theorem card_add_le (f : L → ℕ) (I J : Finset L)
    (h : ∀ x ∈ I, x ∈ J ∧ f x ≠ 0) {i : L} (hi : i ∈ J) :
    I.card + (f i - 1) ≤ ∑ x ∈ J, f x := by
  let g := fun x ↦ if x ∈ I then 1 else 0
  have hh : J.filter (· ∈ I) = I := by
    ext j
    exact mem_filter.trans ⟨fun v ↦ v.2,fun v ↦ ⟨(h j v).1,v⟩⟩
  have hg : I.card = ∑ j ∈ J, g j := by
    simpa only [hh,← card_eq_sum_ones] using
      (sum_filter (s := J) (p := fun x ↦ x ∈ I) (f := fun _ ↦ (1 : ℕ)))
  have ht : (∑ j ∈ J, f j) = (∑ j ∈ J, g j) + ∑ j ∈ J, (f j - g j) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ (Nat.add_sub_of_le ?_).symm
    by_cases hj : j ∈ I
    · change (if j ∈ I then 1 else 0) ≤ f j
      rw [ite_eq_left hj]
      exact Nat.one_le_iff_ne_zero.mpr (h j hj).2
    simp [g,hj]
  rw [ht,hg]
  apply Nat.add_le_add_left
  have hgi : g i ≤ 1 := by by_cases h : i ∈ I <;> simp [g,h]
  exact (Nat.sub_le_sub_left hgi (f i)).trans
    (single_le_sum (f := fun j ↦ f j - g j) (fun _ _ ↦ Nat.zero_le _) hi)

/-- Only the diagonal part of the printed support needs to be compared
with the orbit cutoff. There is no assumption that the two agree. -/
theorem gap (D : Cut (pairs S) A C ρ τ) (e : Evaluation (τ.comp (φ.prodMap φ)) B U W)
    (h : D.Compatible) (hr : ρ.character = (regular G).character)
    (hs : ∀ j, (j,j) ∈ T → A (j,j) ∧ weight S φ j ≠ 0)
    {i : L} (ha : A (i,i)) :
    (∑ p ∈ T, (pairs S).mult ρ p) + (weight S φ i ^ 2 - 1) ≤ Nat.card U := by
  rw [printed S hr, count S φ D e h hr]
  refine card_add_le (fun j ↦ weight S φ j ^ 2) _ _ ?_ (mem_filter.mpr ⟨mem_univ i,ha⟩)
  intro j hj
  obtain ⟨a,hw⟩ := hs j (mem_filter.mp hj).2
  exact ⟨mem_filter.mpr ⟨mem_univ _,a⟩,pow_ne_zero 2 hw⟩

theorem gap_of_sign (D : Cut (pairs S) A C ρ τ)
    (e : Evaluation (τ.comp (φ.prodMap φ)) B U W)
    (h : D.Compatible) (hr : ρ.character = (regular G).character)
    (hs : ∀ j, (j,j) ∈ T → A (j,j) ∧ weight S φ j ≠ 0)
    (χ : G →* ℂ) (j : L → L)
    (act : ∀ k, (S.action (j k)).Equiv (twist χ (S.action k)))
    {i : L} (ha : A (i,i)) :
    (univ.filter fun k ↦ (k,k) ∈ T).card +
      ((inducedMultiplicity φ (χ.comp φ) (S.action (j i))) ^ 2 - 1) ≤ Nat.card U := by
  rw [← printed S hr T,sign_restriction χ j act i]
  exact gap S φ D e h hr hs ha

end BMSZ.Counting.Continuation.RegularDiagonal
