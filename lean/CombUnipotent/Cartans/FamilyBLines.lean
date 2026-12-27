import CombUnipotent.Cartans.FamilyLines
import CombUnipotent.Cartans.BTable

/-! # Odd orthogonal stabilizers and signs at arbitrary representatives -/

noncomputable section

namespace BMSZ.Counting.CartanB
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open Cartans Orbit Symbols Continuation
open scoped Classical

namespace Frame
variable {T A I J B G U V : Type} {s r s' r' t u c d l : ℕ}
  [Fintype T] [Fintype A] [Fintype B] [Fintype G]
  {e : B ⊕ G ≃ Axes T A (Fin s) (Fin r)}
  {f : U ⊕ V ≃ Axes I J (Fin s) (Fin r)}

def Comparison.change [Fintype I] [Fintype U] [Fintype V]
    {v : Frame e} {z : Frame f} {ρ : IntegralWeyl B G ≃* IntegralWeyl U V}
    (D : Comparison v z ρ) : InducingChange ρ v.orbitLine z.orbitLine where
  base := D.shift⁻¹
  small := D.small
  square x := by
    change D.shift⁻¹ * (D.shift * ρ x.val * D.shift⁻¹) = ρ x.val * D.shift⁻¹
    rw [mul_assoc D.shift,inv_mul_cancel_left]
  sign := D.small_sign

theorem compare_lines (v : Frame e)
    (a : B ≃ BadAxes (Fin t) (Fin c) (Fin d))
    (b : G ≃ GoodAxes (Fin u) (Fin l) (Fin s') (Fin r'))
    (ht : v.data.t₁ = t) (hu : v.data.t₂ = u)
    (hc : v.data.c = c) (hd : v.data.d = d) (hl : v.data.a' = l)
    (hs : s = s') (hr : r = r') :
    Nonempty (InducingChange (transport a b) v.orbitLine (productLine t u c d l s' r')) := by
  subst s' r'
  have hp : Fintype.card T = Fintype.card (Fin t ⊕ Fin u) := by
    rw [← v.data.complex_count,ht,hu,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  have hq : Fintype.card A = Fintype.card ((Fin c ⊕ Fin d) ⊕ Fin l) := by
    rw [← v.data.split_count,hc,hd,hl]
    simp
  let p := Fintype.equivOfCardEq hp
  let q := Fintype.equivOfCardEq hq
  obtain ⟨h₁,h₂,h₃⟩ := Assignment.base_counts (Fin t) (Fin u) (Fin c) (Fin d) (Fin l)
  simp only [Fintype.card_fin] at h₁ h₂ h₃
  obtain ⟨y,hy⟩ := Assignment.match_counts (Fin s) (Fin r) v.data
    (base (Fin t) (Fin u) (Fin c) (Fin d) (Fin l)) p q
    (ht.trans h₁.symm) (hc.trans h₂.symm) (hd.trans h₃.symm)
  let F := (matchFrames p q a b v (standard t u c d l s r) y hy).change
  let E := toOrbit t u c d l s r
  exact ⟨F.present E.small.toEquiv (fun _ ↦ rfl) E.sign⟩

end Frame

end BMSZ.Counting.CartanB
