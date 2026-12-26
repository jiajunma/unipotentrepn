import CombUnipotent.Specht.BiComplete

/-! # Central averages and character expansion for a finite group -/

noncomputable section

namespace BMSZ.Counting.JInduction
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

private def conjugates [Fintype G] (ρ : Representation ℂ G V) (g : G) :
    ρ.IntertwiningMap ρ where
  toLinearMap := ∑ t, ρ (t * g * t⁻¹)
  isIntertwining' k := by
    change (∑ t, ρ (t * g * t⁻¹)) * ρ k = ρ k * ∑ t, ρ (t * g * t⁻¹)
    rw [sum_mul, mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft k).symm _ _ fun t ↦ ?_
    simp [← map_mul, mul_assoc]

variable [FiniteDimensional ℂ V]

/-- The central sum of translates is scalar on each simple module. -/
theorem central [Fintype G] (ρ : Representation ℂ G V) [ρ.IsIrreducible] (g : G) :
    ∃ c : ℂ, ∀ l : G, c * ρ.character l =
      ∑ t, ρ.character (t * g * t⁻¹ * l) := by
  have := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  have hv : Nontrivial V := ρ.asModuleEquiv.injective.nontrivial
  have hid : IntertwiningMap.id ρ ≠ 0 := by
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    exact fun h ↦ hv (congrArg (fun f : ρ.IntertwiningMap ρ ↦ f v) h)
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hid).mp
    (IsIrreducible.finrank_intertwiningMap_self ρ) (conjugates ρ g)
  have he := congrArg IntertwiningMap.toLinearMap hc
  change c • (1 : Module.End ℂ V) = ∑ t, ρ (t * g * t⁻¹) at he
  refine ⟨c, fun l ↦ ?_⟩
  have ht := congrArg (fun A : Module.End ℂ V ↦ LinearMap.trace ℂ V (A * ρ l)) he
  simpa only [smul_mul_assoc, one_mul, map_smul, smul_eq_mul, sum_mul, ← map_mul,
    map_sum, Representation.character] using ht

variable [Finite G]

theorem averaged (ρ : Representation ℂ G V) [ρ.IsIrreducible] (g l : G) :
    ρ.character g * ρ.character l =
      ρ.character 1 * mean (fun t : G ↦ ρ.character (t * g * t⁻¹ * l)) := by
  let := Fintype.ofFinite G
  obtain ⟨c,hc⟩ := central ρ g
  have ho := hc 1
  simp only [mul_one, char_conj, sum_const, card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card] at ho
  rw [mean_eq, ← hc, ← mul_assoc, mul_right_comm, ← mul_assoc, mul_comm _ c, ho]
  have h := complex_card_ne_zero G
  field_simp

abbrev realize (X : FDRep ℂ G) : Representation ℂ G X.V := X.ρ

/-- A family of simples whose dimension-weighted sum is the regular character. -/
structure Resolution (G ι : Type) [Group G] [Finite G] [Fintype ι] where
  rep : ι → FDRep ℂ G
  simple (i : ι) : (realize (rep i)).IsIrreducible
  regular (g : G) : (∑ i, (realize (rep i)).character 1 * (realize (rep i)).character g) =
    if g = 1 then (Nat.card G : ℂ) else 0

namespace Resolution
variable {ι : Type} [Fintype ι] (S : Resolution G ι)

abbrev action (i : ι) := realize (S.rep i)

theorem columns (g l : G) :
    (∑ i, (S.action i).character g * (S.action i).character l) =
      mean (fun t : G ↦ if t * g * t⁻¹ * l = 1 then (Nat.card G : ℂ) else 0) := by
  simp_rw [← S.regular, mean_sum, mean_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  let := S.simple i
  exact averaged (S.action i) g l

omit [FiniteDimensional ℂ V] in
private theorem average_kernel (ρ : Representation ℂ G V) (g : G) :
    mean (fun l : G ↦ ρ.character l *
      mean (fun t : G ↦ if t * g * t⁻¹ * l⁻¹ = 1 then (Nat.card G : ℂ) else 0)) =
        ρ.character g := by
  let := Fintype.ofFinite G
  simp only [← mean_mul]
  simp only [mean_eq, ← mul_sum, mul_ite, mul_zero, mul_inv_eq_one]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true, char_conj, sum_const, card_univ,
    nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  have h := complex_card_ne_zero G
  field_simp

abbrev mult (ρ : Representation ℂ G V) (i : ι) :=
  finrank ℂ ((S.action i).IntertwiningMap ρ)

theorem expansion (ρ : Representation ℂ G V) (g : G) :
    ρ.character g = ∑ i, (S.mult ρ i : ℂ) * (S.action i).character g := by
  calc
    ρ.character g =
        mean (fun l : G ↦ ρ.character l *
          ∑ i, (S.action i).character g * (S.action i).character l⁻¹) := by
      simp_rw [S.columns]
      exact (average_kernel ρ g).symm
    _ = _ := by
      simp only [mult, mean_hom, mul_sum, mean_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm _ ((S.action i).character g), ← mean_mul]
      exact congrArg mean (funext fun l ↦ mul_left_comm _ _ _)

theorem induction (ρ : Representation ℂ G V) {H : Type} [Group H] [Finite H]
    (φ : H →* G) (χ : H →* ℂ) :
    inducedMultiplicity φ χ ρ =
      ∑ i, S.mult ρ i * inducedMultiplicity φ χ (S.action i) := by
  apply Nat.cast_injective (R := ℂ)
  simp only [mean_mult, S.expansion ρ, sum_mul, mul_assoc, mean_sum, mean_mul,
    Nat.cast_sum, Nat.cast_mul]

end Resolution

end BMSZ.Counting.JInduction
