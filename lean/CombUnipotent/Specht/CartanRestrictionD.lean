import CombUnipotent.Specht.CartanMultiplicityD
import CombUnipotent.Specht.RestrictedTests

/-! # Restriction of the type D Cartan terms against arbitrary even-group representations

The restriction has one summand if the inducing group meets the odd coset.
If the inducing group lies inside the even subgroup, both orientations occur.
-/

noncomputable section

namespace BMSZ.Counting.Wreath.TypeD
open Representation Module SignedPerm Finset Roots
open scoped Classical

variable {I K V : Type} [Fintype I] [Group K] [Finite K]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (φ : K →* SignedPerm I) (ψ : K →* ℂ) (ρ : Representation ℂ (even I) V)

/-- The test representation need not extend to the full signed permutation group. -/
def restrictionTest :=
  finrank ℂ (ρ.IntertwiningMap ((ind φ (characterLine ψ)).comp (even I).subtype))

omit [Finite K] in
theorem restrictionTest_eq :
    restrictionTest φ ψ ρ = inducedMultiplicity φ ψ (coind (even I).subtype ρ) := by
  rw [restrictionTest, reciprocal, ind_hom]

/-- Odd elements in the inducing group identify the two coset contributions. -/
theorem one_coset (ho : ∃ b, parity (φ b) = -1) :
    restrictionTest φ ψ ρ =
      inducedMultiplicity (intoCut (even I) φ) (ψ.comp ((even I).comap φ).subtype) ρ := by
  obtain ⟨b, hb⟩ := ho
  let A := (even I).comap φ
  let := Fintype.ofFinite K
  let := Fintype.ofFinite A
  have hA : Cut A (parity.comp φ) :=
    ⟨fun k ↦ parity_sq _, fun _ ↦ mem_even, b, hb⟩
  let f (k : K) := (coind (even I).subtype ρ).character (φ k) * ψ k⁻¹
  let m (x : A) := ρ.character (intoCut (even I) φ x) * ψ x.val⁻¹
  have hs : (fun k ↦ (parity.comp φ) k * f k) = f := by
    funext k
    change parity (φ k) * f k = f k
    by_cases hk : parity (φ k) = 1
    · rw [hk, one_mul]
    · simp only [f, (odd_double hb).vanishes ρ _ hk, zero_mul, mul_zero]
  let e : A ≃ A := (MulAut.conj b⁻¹).toEquiv.subtypeEquiv (fun k ↦ by
    change φ k ∈ even I ↔ φ (b⁻¹ * k * (b⁻¹)⁻¹) ∈ even I
    rw [mem_even, mem_even, inv_inv, map_mul φ, map_mul φ, map_inv, map_mul, map_mul,
      Wreath.parity_inv, mul_comm (parity (φ b)), mul_assoc, parity_sq, mul_one])
  have he (x : A) : f x.val = m x + m (e x) := by
    have hc : φ b * (intoCut (even I) φ (e x)).val =
        (intoCut (even I) φ x).val * φ b := by
      change φ b * φ (b⁻¹ * x.val * (b⁻¹)⁻¹) = φ x.val * φ b
      rw [inv_inv, map_mul, map_mul, map_inv, ← mul_assoc, mul_inv_cancel_left]
    have hp : ψ (e x).val⁻¹ = ψ x.val⁻¹ := by
      change ψ (b⁻¹ * x.val * (b⁻¹)⁻¹)⁻¹ = _
      rw [inv_inv, mul_inv_rev, mul_inv_rev, inv_inv]
      simpa only [line_char, inv_inv, mul_assoc] using char_conj (characterLine ψ) x.val⁻¹ b⁻¹
    unfold f m
    rw [hp, ← add_mul]
    exact congrArg (· * ψ x.val⁻¹)
      ((odd_double hb).restricted ρ (intoCut (even I) φ x) (intoCut (even I) φ (e x)) hc)
  have ha := hA.averages f
  rw [hs] at ha
  have ht : average A (fun x ↦ f x.val) = average A m + average A m := by
    simp only [average, he, sum_add_distrib, Equiv.sum_comp e m, mul_add]
  apply Nat.cast_injective (R := ℂ)
  rw [restrictionTest_eq, mult_avg, mult_avg]
  change average K f = average A m
  apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
  rw [two_mul, two_mul, ← ha, ht]

/-- The same subgroup with its Cartan coordinates conjugated by a signed permutation. -/
def otherOrientation (a : SignedPerm I) (ι : K →* even I) : K →* even I where
  toFun k := carry a (ι k)
  map_one' := by
    apply Subtype.ext
    simp [carry]
  map_mul' k l := by
    apply Subtype.ext
    simp [carry, mul_assoc]

/-- When the subgroup is entirely even, restriction gives the two orientations. -/
theorem two_cosets (h : ∀ k, φ k ∈ even I) (a : SignedPerm I) (ha : parity a = -1) :
    let ι := φ.codRestrict (even I) h
    restrictionTest φ ψ ρ =
      inducedMultiplicity ι ψ ρ + inducedMultiplicity (otherOrientation a ι) ψ ρ := by
  let := Fintype.ofFinite K
  let ι := φ.codRestrict (even I) h
  have hc (k : K) : (coind (even I).subtype ρ).character (φ k) =
      ρ.character (ι k) + ρ.character (otherOrientation a ι k) :=
    (odd_double ha).restricted ρ (ι k) (carry a (ι k)) (carry_mul a (ι k))
  dsimp only
  apply Nat.cast_injective (R := ℂ)
  rw [restrictionTest_eq, Nat.cast_add, mult_avg, mult_avg, mult_avg]
  simp only [average, hc, add_mul, sum_add_distrib, mul_add]
  rfl

variable (t s r c d : ℕ)

/-- With an unpaired coordinate, the corrected full induction restricted to the even
group agrees in every Hom dimension with induction directly from the stabilizer. -/
theorem cartan_one_coset (hs : 0 < s + r + c + d)
    (σ : Representation ℂ (even (Coordinates t s r c d)) V) :
    restrictionTest (embed false t s r c d) (inducing false t s r c d) σ =
      inducedMultiplicity (intoCut (even _) (embed false t s r c d))
        ((inducing false t s r c d).comp (stabilizer t s r c d).subtype) σ :=
  one_coset _ _ _ (unpaired_odd t s r c d hs)

/-- On a purely paired Cartan the inducing subgroup is even. The printed prime
forces this same condition even in the presence of a nonempty all-c block. -/
theorem paired_even (prime : Bool) (hc : c = 0 ∨ prime = true)
    (k : Factors prime t 0 0 c 0) : embed prime t 0 0 c 0 k ∈ even _ := by
  have hz (g : SignedPerm (Fin 0)) : parity g = 1 := by simp [parity_apply]
  have he : parity k.2.2.1.val = 1 := by
    rcases hc with rfl | rfl
    · exact hz _
    · exact mem_even.mp k.2.2.1.prop
  change parity (blocks (k.1.val, blocks (blocks k.2.1,
    blocks (k.2.2.1.val, k.2.2.2.val)))) = 1
  rw [blocks_parity, mem_even.mp (Paired.H_le k.1.prop), blocks_parity, blocks_parity,
    blocks_parity, hz, hz, he, hz]
  simp

/-- For each test on the even subgroup, both embeddings contribute their own
multiplicity. This includes the purely paired case of the corrected formula. -/
theorem cartan_two_cosets (prime : Bool) (hc : c = 0 ∨ prime = true)
    (σ : Representation ℂ (even (Coordinates t 0 0 c 0)) V)
    (a : SignedPerm (Coordinates t 0 0 c 0)) (ha : parity a = -1) :
    let ι := (embed prime t 0 0 c 0).codRestrict (even _) (paired_even t c prime hc)
    let η := inducing prime t 0 0 c 0
    restrictionTest (embed prime t 0 0 c 0) η σ =
      inducedMultiplicity ι η σ + inducedMultiplicity (otherOrientation a ι) η σ :=
  two_cosets _ _ _ (paired_even t c prime hc) a ha

end BMSZ.Counting.Wreath.TypeD
