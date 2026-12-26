import CombUnipotent.Continuation.Parabolic

/-! # Descent sets characterize the nonzero parabolic products -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]

variable {J I : Type} {r : J → G} {χ : G →* ℂ} {ρ : Representation ℂ G V}

/-- The two properties of the action of simple reflections used below.
The second says that (s-1)V lies in the span of descents of s. -/
structure Graph (r : J → G) (χ : G →* ℂ) (ρ : Representation ℂ G V) (I : Type) where
  b : Basis I ℂ V
  descent : I → Set J
  sign (j : J) : χ (r j) = -1
  neg (i : I) (j : J) : j ∈ descent i → ρ (r j) (b i) = -b i
  coord (i : I) (j : J) : j ∉ descent i → ∀ y, b.coord i (ρ (r j) y) = b.coord i y

namespace Graph
variable [Finite G] (M : Graph r χ ρ I) {S : Set J}

theorem anti_fixed (i : I) :
    parSum (twist χ ρ) (parabolic r (M.descent i)) (M.b i) =
      (Nat.card (parabolic r (M.descent i)) : ℂ) • M.b i := by
  apply par_fixed
  intro j hj
  change χ (r j) • ρ (r j) (M.b i) = M.b i
  rw [M.neg i j hj,M.sign,neg_one_smul,neg_neg]

theorem on_coord (i : I) (h : M.descent i ⊆ S) (y : V) :
    M.b.coord i (parSum ρ (parabolic r Sᶜ) y) =
      (Nat.card (parabolic r Sᶜ) : ℂ) * M.b.coord i y :=
  par_coord (S := Sᶜ) r ρ (M.b.coord i) (fun j hj ↦ M.coord i j (fun hd ↦ hj (h hd))) y

theorem missing (i : I) (h : ¬ S ⊆ M.descent i) (x : V) :
    M.b.coord i (parSum (twist χ ρ) (parabolic r S) x) = 0 := by
  obtain ⟨j,hj,hn⟩ := Set.not_subset.mp h
  let a : parabolic r S := ⟨r j,Subgroup.subset_closure ⟨j,hj,rfl⟩⟩
  let y := parSum (twist χ ρ) (parabolic r S) x
  have he : χ (r j) • ρ (r j) y = y := par_left (twist χ ρ) _ a x
  have hf := congrArg (M.b.coord i) he
  rw [M.sign,neg_one_smul,map_neg,M.coord i j hn] at hf
  have : (2:ℂ) * M.b.coord i y = 0 := by rw [two_mul,← neg_eq_iff_add_eq_zero]; exact hf
  exact (mul_eq_zero.mp this).resolve_left (by norm_num)

theorem kills (i : I) (h : ¬ M.descent i ⊆ S) :
    parSum ρ (parabolic r Sᶜ) (M.b i) = 0 := by
  obtain ⟨j,hj,hn⟩ := Set.not_subset.mp h
  let a : parabolic r Sᶜ := ⟨r j,Subgroup.subset_closure ⟨j,hn,rfl⟩⟩
  have he := par_right ρ _ a (M.b i)
  change parSum ρ (parabolic r Sᶜ) (ρ (r j) (M.b i)) = _ at he
  rw [M.neg i j hj,map_neg] at he
  have : (2 : ℂ) • parSum ρ (parabolic r Sᶜ) (M.b i) = 0 := by
    rw [two_smul,← neg_eq_iff_add_eq_zero]; exact he
  exact (smul_eq_zero.mp this).resolve_left (by norm_num)

/-- Equation (3.26) in coordinates, with the normalization restored. -/
theorem eq_3_26 (i j : I) (h : M.descent j ⊆ M.descent i) :
    M.b.coord j (normalized r χ ρ (M.descent i) (M.b i)) = M.b.coord j (M.b i) := by
  let := Fintype.ofFinite (parabolic r (M.descent i)ᶜ)
  let := Fintype.ofFinite (parabolic r (M.descent i))
  rw [normalized,LinearMap.smul_apply,num,mul_apply_eq_comp,M.anti_fixed,
    map_smul,map_smul,map_smul,M.on_coord j h,smul_eq_mul,smul_eq_mul]
  have hp := complex_card_ne_zero (parabolic r (M.descent i)ᶜ)
  have hn := complex_card_ne_zero (parabolic r (M.descent i))
  field_simp

theorem occurs (i : I) : M.descent i ∈ tau r χ ρ := by
  intro hz
  have he := M.eq_3_26 i i Set.Subset.rfl
  simp [hz] at he

theorem absent [Fintype I] (h : S ∉ Set.range M.descent) : num r χ ρ S = 0 := by
  apply LinearMap.ext
  intro x
  let y := parSum (twist χ ρ) (parabolic r S) x
  change parSum ρ (parabolic r Sᶜ) y = 0
  rw [← M.b.sum_repr y,map_sum]
  apply sum_eq_zero
  intro i _
  rw [map_smul]
  by_cases hx : M.descent i ⊆ S
  · have hn : ¬ S ⊆ M.descent i := fun h₀ ↦ h ⟨i,Set.Subset.antisymm hx h₀⟩
    rw [show M.b.repr y i = 0 from M.missing i hn x,zero_smul]
  · rw [M.kills i hx,smul_zero]

include M in
theorem tau_eq [Fintype I] : tau r χ ρ = Set.range M.descent := by
  ext S
  constructor
  · intro hs
    by_contra hn
    exact (mem_tau r χ ρ S).mp hs (M.absent hn)
  · rintro ⟨i,rfl⟩
    exact M.occurs i

end Graph

end BMSZ.Counting.Continuation
