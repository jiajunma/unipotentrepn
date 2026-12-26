import CombUnipotent.Symmetric.Prop74

/-! # The type A signature and parity tests of Lemmas 6.3 and 7.6 -/

noncomputable section

namespace BMSZ.Counting.Symmetric
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {a b n m z : ℕ} {P Q R : YoungDiagram}
open Wreath.Source CrossAction
open BMSZ.Counting.Cartans (OrbitTable)
open BMSZ.TypeA BMSZ.Orbit
variable {xs : DualPart} {p : ℕ} {cv : Bool} {pq : Signs}

def fits (xs : DualPart) (cv : Bool) (pq : Signs) : Prop :=
  let m := (other xs (required cv xs)).sum
  m % 2 = 0 ∧ m/2 ≤ pq.1 ∧ m/2 ≤ pq.2

instance : Decidable (fits xs cv pq) := by unfold fits; infer_instance

/-- In the excluded range Lemma 6.3 says there is no parameter. -/
def NoParameters {G : Type} [Group G] (ρ : FDRep ℂ G) : Prop :=
  ∃ Y : OrbitTable G, Y.Standard (realize ρ) ∧ IsEmpty Y.C

theorem NoParameters.hom {G : Type} [Group G] [Finite G] {ρ : FDRep ℂ G}
    (h : NoParameters ρ) {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (σ : Representation ℂ G V) : finrank ℂ (σ.IntertwiningMap (realize ρ)) = 0 := by
  obtain ⟨Y,hy,hc⟩ := h
  have hz (g : G) : (realize ρ).character g = 0 := (hy g).trans (Fintype.sum_empty _)
  apply Nat.cast_injective (R := ℂ)
  simp only [mean_hom,hz,zero_mul,mean_const,Nat.cast_zero]

theorem NoParameters.zero {ρ : FDRep ℂ (acting P Q)} (h : NoParameters ρ) :
    coefficient P Q ρ = 0 := by
  exact NoParameters.hom (G := Perm (Fin P.card) × Perm (Fin Q.card)) h
    (outer (young (part P)) (young (part Q)))

def UnitaryInput (hs : xs.SortedGE) (cv : Bool) (pq : Signs) (ρ : space hs (required cv xs)) : Prop :=
  let p := required cv xs
  let k := (other xs p).sum/2
  if fits xs cv pq then
    Nonempty (Comparison ρ (Cartans.even (secondary hs p).card false)
      (Cartans.unitary (primary hs p).card (residual pq k)))
  else NoParameters ρ

theorem outside (hs : xs.SortedGE) (h : ¬fits xs cv pq) :
    Matching.unitaryProduct cv xs hs pq = 0 := by
  unfold fits at h
  dsimp only [Matching.unitaryProduct]
  split
  · next hp =>
    have he : (secondary hs (required cv xs)).card ≠
        2 * ((secondary hs (required cv xs)).card/2) := by
      intro hk
      rw [secondary,card_diagram] at hk
      exact h ⟨by omega,hp⟩
    rw [Matching.coreDim,dite_eq_right he,zero_mul]
  · rfl

theorem coefficient_unitary (hs : xs.SortedGE) {ρ : space hs (required cv xs)}
    (D : UnitaryInput hs cv pq ρ) :
    coeff hs (required cv xs) ρ = Matching.unitaryProduct cv xs hs pq := by
  dsimp only [UnitaryInput] at D
  split at D
  · next h =>
    obtain ⟨T⟩ := D
    rw [coeff,product_eq T,Cartans.at_even,Cartans.at_unitary]
    exact (ite_eq_left h.2).symm
  · next h =>
    rw [outside hs h]
    exact NoParameters.zero (P := secondary hs (required cv xs)) (Q := primary hs (required cv xs)) D

theorem lemma_7_6 (hs : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x)
    {ρ : space hs (required cv xs)} (D : UnitaryInput hs cv pq ρ)
    (h : coeff hs (required cv xs) ρ ≠ 0) :
    fits xs cv pq ∧ TypeA.Paired xs (required cv xs) := by
  rw [coefficient_unitary hs D] at h
  refine ⟨by_contra fun hnf ↦ h (outside hs hnf),?_⟩
  dsimp only [Matching.unitaryProduct] at h
  rw [Matching.bad_count hs hp] at h
  by_contra he
  simp [he] at h

end BMSZ.Counting.Symmetric
