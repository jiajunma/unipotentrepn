import CombUnipotent.Continuation.DiagonalWeight

/-!
# A support bound without identifying the two label sets

The printed corollaries sum over the support of capital J. The weighted
theorem sums over labels in an orbit cutoff. To disprove the bound we
only need inclusion on contributing labels. No multiplicity-free
decomposition or reverse inclusion is presupposed here.
-/

noncomputable section
namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl JInduction
open scoped Classical TensorProduct

variable {G H L : Type} [Group G] [Group H] [Finite G] [Fintype L]
  {S : Resolution G L} {A : L → Prop} {φ : H →* G} {T : Finset L}

/-- A label outside the cutoff may be ignored if its continuation
multiplicity is zero. -/
def Retained (S : Resolution G L) (A : L → Prop) (φ : H →* G) (T : Finset L)
    (m : L → ℕ) : Prop :=
  ∀ l ∈ T, m l ≠ 0 → Active S A φ l

theorem retained_split {m : L → ℕ} (hr : Retained S A φ T m) :
    (∑ l with A l, m l * weight S φ l) =
      (∑ l ∈ T, m l) + (∑ l ∈ T, m l * (weight S φ l - 1)) +
        ∑ l ∈ univ.filter A \ T, m l * weight S φ l := by
  have he : (∑ l ∈ T, m l) + (∑ l ∈ T, m l * (weight S φ l - 1)) =
      ∑ l ∈ T ∩ univ.filter A, m l * weight S φ l := by
    rw [← sum_add_distrib]
    symm
    refine sum_subset_zero_on_sdiff inter_subset_left ?_ ?_
    · intro l hl
      obtain ⟨ht,hx⟩ := mem_sdiff.mp hl
      have hz : m l = 0 := by
        by_contra hm
        exact hx (mem_inter.mpr ⟨ht,mem_filter.mpr ⟨mem_univ _,(hr l ht hm).1⟩⟩)
      rw [hz,zero_mul,add_zero]
    · intro l hl
      by_cases hm : m l = 0
      · simp [hm]
      have hp := (hr l (mem_inter.mp hl).1 hm).2
      have h : 1 + (weight S φ l - 1) = weight S φ l := by omega
      simpa only [mul_add,mul_one] using (congrArg (m l * ·) h).symm
  have hd : univ.filter A \ T = univ.filter A \ (T ∩ univ.filter A) := by
    ext l
    simp only [mem_sdiff,mem_inter]
    tauto
  rw [he,hd,add_comm,Finset.sum_sdiff (inter_subset_right : T ∩ univ.filter A ⊆ univ.filter A)]

theorem retained_le_active [Fintype {l // Active S A φ l}]
    {m : L → ℕ} (hr : Retained S A φ T m) :
    (∑ l ∈ T, m l) ≤ ∑ l : {l // Active S A φ l}, m l.val := by
  rw [← sum_subtype (univ.filter (Active S A φ)) (by simp) m]
  have he : (∑ l ∈ T, m l) = ∑ l ∈ T ∩ univ.filter (Active S A φ), m l := by
    symm
    apply sum_subset inter_subset_left
    intro l hl hn
    by_contra hm
    exact hn (mem_inter.mpr ⟨hl,mem_filter.mpr ⟨mem_univ _,hr l hl hm⟩⟩)
  rw [he]
  exact sum_le_sum_of_subset inter_subset_right

variable [Finite H] {C V X B U W : Type} [Fintype C]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ X]
  {ρ : Representation ℂ G V} {τ : Representation ℂ G X}

theorem sign_restriction (χ : G →* ℂ) (j : L → L)
    (act : ∀ l, (S.action (j l)).Equiv (twist χ (S.action l))) (l : L) :
    inducedMultiplicity φ (χ.comp φ) (S.action (j l)) = weight S φ l := by
  apply Nat.cast_injective (R := ℂ)
  rw [weight,mean_mult,mean_mult,char_iso (act l)]
  apply congrArg mean
  funext h
  rw [char_twist,MonoidHom.comp_apply,mul_comm (χ _),mul_assoc,← map_mul,
    ← map_mul,mul_inv_cancel,map_one φ,map_one χ,MonoidHom.one_apply]

/-- The retained constituents before twisting lie in the family of a
single inducing label. Only preservation of families under twisting
is used. The distinguished label need not remain special after twisting. -/
theorem retained_of_family {Ω : Type*} (family : L → Ω) (a : L) (χ : G →* ℂ)
    (j : L → L) (hj : Function.Involutive j)
    (act : ∀ l, (S.action (j l)).Equiv (twist χ (S.action l)))
    (hs : ∀ l b, family l = family b → family (j l) = family (j b))
    (ha : A (j a)) (hc : ∀ l b, family l = family b → A b → A l)
    {m : L → ℕ} (ht : ∀ l ∈ T, m l ≠ 0 → family (j l) = family a ∧
        inducedMultiplicity φ (χ.comp φ) (S.action (j l)) ≠ 0) :
    Retained S A φ T m := by
  intro l hl hm
  obtain ⟨he,hw⟩ := ht l hl hm
  have he' := hs _ _ he
  rw [hj l] at he'
  rw [sign_restriction χ j act l] at hw
  exact ⟨hc _ _ he' ha,hw⟩

/-- Exact condition for the printed bound under the weighted equality.
The second condition is needed unless the support identification has
already been made. -/
theorem retained_bound_iff (D : Cut S A C ρ τ) (e : Evaluation (τ.comp φ) B U W)
    (h : D.Compatible) (hr : Retained S A φ T (S.mult ρ)) :
    Nat.card U ≤ (∑ l ∈ T, S.mult ρ l) ↔
      (∀ l ∈ T, S.mult ρ l ≠ 0 → weight S φ l = 1) ∧
      (∀ l, Active S A φ l → S.mult ρ l ≠ 0 → l ∈ T) := by
  rw [thm_5_3 D e h,retained_split hr]
  constructor
  · intro hb
    constructor
    · intro l hl hm
      have hw := (hr l hl hm).2
      have hs := single_le_sum (f := fun v ↦ S.mult ρ v * (weight S φ v - 1))
        (fun _ _ ↦ Nat.zero_le _) hl
      have hu := Nat.le_mul_of_pos_left (weight S φ l - 1) (Nat.pos_of_ne_zero hm)
      omega
    · intro l hl hm
      by_contra ht
      have hi : l ∈ univ.filter A \ T := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hl.1⟩,ht⟩
      have hs := single_le_sum (f := fun v ↦ S.mult ρ v * weight S φ v)
        (fun _ _ ↦ Nat.zero_le _) hi
      have hp := Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hl.2)
      omega
  · rintro ⟨ha,hb⟩
    have h₁ : ∑ l ∈ T, S.mult ρ l * (weight S φ l - 1) = 0 := by
      refine sum_eq_zero fun l hl ↦ ?_
      by_cases hm : S.mult ρ l = 0
      · rw [hm,zero_mul]
      rw [ha l hl hm,Nat.sub_self,mul_zero]
    have h₂ : ∑ l ∈ univ.filter A \ T, S.mult ρ l * weight S φ l = 0 := by
      apply sum_eq_zero
      intro l hl
      obtain ⟨ha,ht⟩ := mem_sdiff.mp hl
      by_cases hm : S.mult ρ l = 0
      · rw [hm,zero_mul]
      have hw : weight S φ l = 0 := by
        by_contra hp
        exact ht (hb l ⟨(mem_filter.mp ha).2,hp⟩ hm)
      rw [hw,mul_zero]
    rw [h₁,h₂,add_zero,add_zero]

theorem retained_diagonal_excess (D : Cut S A C ρ τ) (e : Evaluation (τ.comp φ) B U W)
    (h : D.Compatible) (hr : Retained S A φ T (S.mult ρ))
    {l : L} (ha : A l) (hm : S.mult ρ l ≠ 0)
    (P : Test) (χ : P.W →* ℂ) (hq : ∀ g, χ g * χ g = 1)
    (ht : (standard S φ l).SameTrace (P.signTwist χ).diagonal) :
    (∑ v ∈ T, S.mult ρ v) +
      ((inducedMultiplicity P.φ (χ.comp P.φ) P.action) ^ 2 - 1) ≤ Nat.card U :=
  le_trans (Nat.add_le_add_right (retained_le_active hr) _)
    (diagonal_sign_excess D e h ha hm P χ hq ht)

end BMSZ.Counting.Continuation
