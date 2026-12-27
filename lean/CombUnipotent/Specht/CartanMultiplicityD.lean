import CombUnipotent.Specht.CartanSignD
import CombUnipotent.CountingProof.SplitZero

/-! # Direct induction from the even Cartan stabilizer in type D -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Finset Representation SignedPerm
open scoped Classical

variable {G K V : Type} [Group G] [Group K] [Finite G] [Finite K]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (H : Subgroup G) (φ : K →* G) (ψ : K →* ℂ) (σ : Representation ℂ G V)

/-- Map the inverse image of H directly to H. -/
def intoCut : H.comap φ →* H :=
  (φ.comp (H.comap φ).subtype).codRestrict _ (fun x ↦ x.prop)

def fromIntersection :=
  inducedMultiplicity (intoCut H φ) (ψ.comp (H.comap φ).subtype) (σ.comp H.subtype)

variable {H} {χ : G →* ℂ}

/-- One double coset when the inducing subgroup meets the nonidentity coset. -/
theorem Cut.transverse (cut : Cut H χ) (ho : ∃ k, χ (φ k) = -1) :
    restricted H φ ψ σ = fromIntersection H φ ψ σ := by
  let := Fintype.ofFinite K
  let := Fintype.ofFinite (H.comap φ)
  have hk : Cut (H.comap φ) (χ.comp φ) :=
    ⟨fun k ↦ cut.sq _, fun k ↦ cut.mem _, ho⟩
  apply Nat.cast_injective (R := ℂ)
  rw [cut.restriction, Nat.cast_add, fromIntersection, mult_avg, mult_avg, mult_avg]
  simp only [char_twist, mul_assoc]
  exact (hk.averages (fun k ↦ σ.character (φ k) * ψ k⁻¹)).symm

namespace TypeD

open Paired Roots
variable (t s r c d : ℕ)

/-- Trivial multiplicity calculated directly in the even group with one Cartan orbit. -/
def direct :=
  fromIntersection (even _) (embed false t s r c d) (inducing false t s r c d) (characterLine 1)

/-- Test the actual even stabilizer against its imaginary sign. -/
theorem direct_iff :
    direct t s r c d = if (∀ x : stabilizer t s r c d, inducing false t s r c d x.val = 1)
      then 1 else 0 := by
  unfold direct fromIntersection
  change inducedMultiplicity _ _ (characterLine 1) = _
  rw [line_mult]
  refine if_congr ?_ rfl rfl
  exact ⟨fun h x ↦ (DFunLike.congr_fun h x).symm, fun h ↦ MonoidHom.ext fun x ↦ (h x).symm⟩

theorem paired_zero (ht : 0 < t) : direct t s r c d = 0 := by
  let i : Fin t := ⟨0, ht⟩
  let g : H (Fin t) := ⟨negatePair i, negate_mem i⟩
  let u : Factors false t s r c d := (g, 1)
  have hu : u ∈ stabilizer t s r c d := by
    change merge t s r c d u ∈ realWeyl t s r _
    rw [real_parity]
    simp [merge, u]
  rw [direct_iff]
  apply ite_eq_right
  intro h
  have he : inducing false t s r c d (g, 1) = 1 := h ⟨u, hu⟩
  norm_num [inducing, pairChar, show eta g = -1 from eta_negate i] at he

theorem embed_parity (g : SignedPerm (Fin s)) (f : SignedPerm (Fin r))
    (x : SignedPerm (Fin c)) (y : SignedPerm (Fin d)) :
    parity (embed false t s r c d (1, (g, f), ⟨x, Subgroup.mem_top _⟩, ⟨y, Subgroup.mem_top _⟩)) =
      parity g * parity f * (parity x * parity y) := by
  change parity (blocks ((1 : SignedPerm (Doubled (Fin t))),
    blocks (blocks (g, f), blocks (x, y)))) = _
  rw [blocks_parity, map_one, one_mul, blocks_parity, blocks_parity, blocks_parity]

/-- On any non-paired coordinate there is a single sign change. -/
theorem unpaired_odd (hn : 0 < s + r + c + d) :
    ∃ k, parity (embed false t s r c d k) = -1 := by
  suffices ∃ (g : SignedPerm (Fin s)) (f : SignedPerm (Fin r))
      (x : SignedPerm (Fin c)) (y : SignedPerm (Fin d)),
      parity g * parity f * (parity x * parity y) = -1 by
    obtain ⟨g, f, x, y, h⟩ := this
    exact ⟨_, (embed_parity t s r c d g f x y).trans h⟩
  by_cases hs : 0 < s
  · exact ⟨SignedPerm.flip ⟨0,hs⟩, 1, 1, 1, by simp⟩
  by_cases hr : 0 < r
  · exact ⟨1, SignedPerm.flip ⟨0,hr⟩, 1, 1, by simp⟩
  by_cases hc : 0 < c
  · exact ⟨1, 1, SignedPerm.flip ⟨0,hc⟩, 1, by simp⟩
  exact ⟨1, 1, 1, SignedPerm.flip ⟨0,by omega⟩, by simp⟩

theorem direct_eq (hn : 0 < 2*t + s + r + c + d) :
    direct t s r c d = term false t s r c d := by
  by_cases ht : 0 < t
  · rw [paired_zero t s r c d ht, test _ _ _ _ _ _ hn]
    simp [ht.ne']
  have h : t = 0 := by omega
  subst t
  have hc : 0 < Fintype.card (Coordinates 0 s r c d) := by
    simp [Coordinates, Doubled]
    omega
  let := Fintype.card_pos_iff.mp hc
  exact ((signed_cut _).transverse _ _ _ (unpaired_odd 0 s r c d (by omega))).symm

/-- The test in Theorem 4.5, expressed using the positive imaginary roots of the
normalizer and the action on the component group, without a choice of row subgroup. -/
def orbitTest :=
  if ∀ x : realWeyl t s r (Fin c ⊕ Fin d),
      cross x.val.2.2 (splitChar c d) = splitChar c d → imaginaryProduct x.val = 1
  then 1 else 0

theorem orbitTest_eq : orbitTest t s r c d = direct t s r c d := by
  rw [direct_iff, orbitTest]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · intro h y
    obtain ⟨he, hc⟩ := (stabilizer_iff t s r c d _).mp ⟨y, rfl⟩
    rw [← imaginary_inducing]
    exact h ⟨_, he⟩ hc
  · rintro h ⟨x, he⟩ hc
    obtain ⟨y, rfl⟩ := (stabilizer_iff t s r c d x).mpr ⟨he, hc⟩
    exact (imaginary_inducing y.val).trans (h y)

theorem orbitTest_value (hn : 0 < 2*t + s + r + c + d) :
    orbitTest t s r c d = if t = 0 ∧ s ≤ 1 ∧ r ≤ 1 then 1 else 0 := by
  rw [orbitTest_eq, direct_eq _ _ _ _ _ hn, test _ _ _ _ _ _ hn]
  simp

/-- In positive rank, any multiplicity of the purely paired Cartan classes
gives the same trivial multiplicity since those classes contribute zero. -/
def orbitTerms (copies n t r : ℕ) :=
  if 2*t + 2*r ≤ n then
    let a := n - 2*t - 2*r
    (if r + a = 0 then copies else 1) *
      ∑ c ∈ range (a+1), orbitTest t r r c (a-c)
  else 0

def orbitTotal (copies n : ℕ) :=
  ∑ t ∈ range (n+1), ∑ r ∈ range (n+1), orbitTerms copies n t r

variable {n : ℕ} (hn : 0 < n) (copies : ℕ)
include hn

theorem orbitTerms_eq (t r : ℕ) : orbitTerms copies n t r = terms false n t r := by
  unfold orbitTerms terms
  split
  · next h =>
    let a := n - 2*t - 2*r
    have he (c : ℕ) (hc : c ∈ range (a+1)) :
        orbitTest t r r c (a-c) = term false t r r c (a-c) := by
      rw [mem_range] at hc
      rw [orbitTest_eq, direct_eq _ _ _ _ _ (by unfold a at *; omega)]
    dsimp only
    rw [sum_congr rfl he]
    split
    · next hp =>
      have ht : 0 < t := by omega
      have hz : ∑ c ∈ range (a+1), term false t r r c (a-c) = 0 := by
        refine sum_eq_zero fun c _ ↦ ?_
        rw [← direct_eq _ _ _ _ _ (by omega), paired_zero _ _ _ _ _ ht]
      rw [hz, mul_zero]
    · rw [one_mul]
  · rfl

theorem orbitTotal_eq : orbitTotal copies n = 2*n := by
  simp only [orbitTotal, orbitTerms_eq hn]
  change total false n = 2*n
  simp [total_eq false hn]

/-- The direct orbit calculation agrees with the recursive count for every positive rank.
The printed induction has one extra copy in every such rank. -/
theorem zero_comparison (i : Branch) :
    count? (List.replicate (2*n) 1) .D (n,n) i = some (orbitTotal copies n) ∧
    total true n = orbitTotal copies n + 1 ∧
    splitDimension false n = Nat.card (ComponentChar (Fin n)) ∧
    Nat.card (ComponentChar (Fin n)) < splitDimension true n := by
  rw [count?_split_zero hn, orbitTotal_eq hn, total_eq true hn, component_card,
    split_dimension, split_dimension]
  have hp : 2 ^ 1 ≤ (2 : ℕ) ^ n := Nat.pow_le_pow_right (by decide) hn
  simp [pow_succ]
  omega

end TypeD
end BMSZ.Counting.Wreath
