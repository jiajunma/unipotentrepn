import CombUnipotent.Cartans.RealMatrixLinear
import CombUnipotent.Cartans.RealMatrixWedge

/-! # Separation forces intertwiners between Cartans to match their weight lines -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Change
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open FormData
variable {I K : Type} [DecidableEq I] [DecidableEq K]
  {S : Set (I → ℂ)} {T : Set (K → ℂ)} (f : Vec I ≃ₗ[ℂ] Vec K)

def separates (S : Set (I → ℂ)) : Prop := ∀ i j, i ≠ j → ∃ z ∈ S, z i ≠ z j

def across (f : Vec I ≃ₗ[ℂ] Vec K) (S : Set (I → ℂ)) (T : Set (K → ℂ)) : Prop :=
  (∀ z ∈ S, ∃ w ∈ T, ∀ x, f (scales z x) = scales w (f x)) ∧
    (∀ w ∈ T, ∃ z ∈ S, ∀ x, f (scales z x) = scales w (f x))

theorem letter_ne (i : I) : letter i ≠ 0 := by
  intro he
  simpa [letter_apply] using congrFun he i

theorem letter_scale (i : I) (z : I → ℂ) : scales z (letter i) = z i • letter i := by
  funext j
  by_cases h : j = i <;> simp [scales,letter_apply,h]

omit [DecidableEq K] in
theorem same_value {z : I → ℂ} {w : K → ℂ} (he : ∀ x, f (scales z x) = scales w (f x))
    {i : I} {k : K} (h : f (letter i) k ≠ 0) : z i = w k := by
  have hi := he (letter i)
  rw [letter_scale,map_smul] at hi
  have hx : z i * f (letter i) k = f (letter i) k * w k := congrFun hi k
  exact mul_right_cancel₀ h (hx.trans (mul_comm _ _))

omit [DecidableEq K] in
theorem unique_value (ht : separates T) (ha : across f S T)
    {i : I} {k l : K} (hk : f (letter i) k ≠ 0) (hl : f (letter i) l ≠ 0) : k = l := by
  by_contra hn
  obtain ⟨w,hw,hne⟩ := ht k l hn
  obtain ⟨z,_,he⟩ := ha.2 w hw
  exact hne ((same_value f he hk).symm.trans (same_value f he hl))

omit [DecidableEq K] in
theorem index_inj (hs : separates S) (ha : across f S T)
    {k : K} {i j : I} (hi : f (letter i) k ≠ 0) (hj : f (letter j) k ≠ 0) : i = j := by
  by_contra hn
  obtain ⟨z,hz,hne⟩ := hs i j hn
  obtain ⟨w,_,he⟩ := ha.1 z hz
  exact hne ((same_value f he hi).trans (same_value f he hj).symm)

def lineMap (f : Vec I ≃ₗ[ℂ] Vec K) (e : I ≃ K) (c : I → ℂ) : Prop :=
  ∀ i, c i ≠ 0 ∧ f (letter i) = c i • letter (e i)

theorem match_lines [Fintype I] [Fintype K] (hs : separates S) (ht : separates T)
    (ha : across f S T) : ∃ e c, lineMap f e c := by
  have hex (i : I) : ∃ k, f (letter i) k ≠ 0 :=
    Function.ne_iff.mp (fun h ↦ letter_ne i (f.injective (h.trans (map_zero f).symm)))
  choose q hq using hex
  have hi : Function.Injective q := by
    intro i j h
    exact index_inj f hs ha (hq i) (h.symm ▸ hq j)
  have hc : Fintype.card I = Fintype.card K := by
    simpa only [Vec,Module.finrank_pi] using f.finrank_eq
  let e := Equiv.ofBijective q ((Fintype.bijective_iff_injective_and_card q).mpr ⟨hi,hc⟩)
  refine ⟨e,(fun i ↦ f (letter i) (q i)),fun i ↦ ⟨hq i,?_⟩⟩
  funext k
  rw [Pi.smul_apply,letter_apply,show e i = q i from rfl]
  by_cases h : k = q i
  · rw [ite_eq_left h,h,smul_eq_mul,mul_one]
  · rw [ite_eq_right h,smul_zero]
    by_contra hn
    exact h (unique_value f ht ha hn (hq i))

end BMSZ.Counting.RealMatrix.Change
