import CombUnipotent.Cartans.EvenTable

/-! # Exact orientation counts including the zero-rank boundary -/

noncomputable section

namespace BMSZ.Counting.CartanD
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp
open scoped Classical

open Roots
variable {B G : Type} [Fintype B] [Fintype G]

def det : Cross B G →* ℂ := parity.comp blocks

theorem det_iff (x : Cross B G) : x ∈ Wreath.joint B G ↔ det x = 1 := Iff.rfl

theorem det_sq (x : Cross B G) : det x * det x = 1 := parity_sq _

theorem det_cases (x : Cross B G) : det x = 1 ∨ det x = -1 :=
  sq_eq_one_iff.mp (by rw [pow_two,det_sq])

theorem det_neg (h : 0 < Fintype.card B + Fintype.card G) : ∃ x : Cross B G, det x = -1 := by
  by_cases hb : 0 < Fintype.card B
  · obtain ⟨i⟩ := Fintype.card_pos_iff.mp hb
    exact ⟨(SignedPerm.flip i,1),by simp [det,blocks_parity]⟩
  · obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card G by omega)
    exact ⟨(1,SignedPerm.flip i),by simp [det,blocks_parity]⟩

abbrev DirectionsOf (K : Subgroup (Cross B G)) := BiOrbit.Quotient (Wreath.joint B G) K

variable (K : Subgroup (Cross B G))

def direction (x : Cross B G) : DirectionsOf K := BiOrbit.mk _ _ x

theorem direction_eq {x y : Cross B G} (h : det x = det y) :
    direction K x = direction K y := by
  apply BiOrbit.eq.mpr
  refine ⟨y*x⁻¹,?_,1,K.one_mem,by group⟩
  rw [det_iff,map_mul,← h,← map_mul,mul_inv_cancel,map_one]

theorem single (h : Fintype.card B + Fintype.card G = 0 ∨ ∃ k : K, det k.val = -1) :
    Nat.card (DirectionsOf K) = 1 := by
  have hc (x : Cross B G) : direction K 1 = direction K x := by
    rcases det_cases x with hx|hx
    · exact direction_eq K ((map_one det).trans hx.symm)
    rcases h with h|⟨k,hk⟩
    · have : IsEmpty B := Fintype.card_eq_zero_iff.mp (by omega)
      have : IsEmpty G := Fintype.card_eq_zero_iff.mp (by omega)
      exact direction_eq K (by simp [det,parity_apply])
    · refine Eq.trans (b := direction K k.val) ?_ (direction_eq K (hk.trans hx.symm))
      exact BiOrbit.eq.mpr ⟨1,Subgroup.one_mem _,k.val,k.property,by simp⟩
  have : Function.Bijective (fun _ : Unit ↦ direction K 1) :=
    ⟨fun _ _ _ ↦ Subsingleton.elim _ _,fun x ↦ ⟨(),(hc x.out).trans (BiOrbit.out_eq' x)⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ this),Nat.card_eq_fintype_card,Fintype.card_unit]

theorem two (h : 0 < Fintype.card B + Fintype.card G) (he : ∀ k : K, det k.val = 1) :
    Nat.card (DirectionsOf K) = 2 := by
  obtain ⟨a,ha⟩ := det_neg h
  let f (b : Bool) := direction K (if b then a else 1)
  have hn : f false ≠ f true := by
    intro hf
    have h₁ : direction K 1 = direction K a := hf
    obtain ⟨x,hx,k,hk,hs⟩ := BiOrbit.eq.mp h₁
    have hs' : det a = 1 := by rw [hs,map_mul,map_mul,map_one,(det_iff _).mp hx,he ⟨k,hk⟩,mul_one,mul_one]
    norm_num [hs'] at ha
  have hi : Function.Injective f := by
    rintro (_|_) (_|_) hf <;> first | rfl | exact (hn hf).elim | exact (hn hf.symm).elim
  have hs : Function.Surjective f := by
    intro z
    rcases det_cases z.out with hz|hz
    · exact ⟨false,(direction_eq K ((map_one det).trans hz.symm)).trans (BiOrbit.out_eq' z)⟩
    · exact ⟨true,(direction_eq K (ha.trans hz.symm)).trans (BiOrbit.out_eq' z)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩),Nat.card_eq_fintype_card,Fintype.card_bool]

end BMSZ.Counting.CartanD
