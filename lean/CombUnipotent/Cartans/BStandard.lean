import CombUnipotent.Cartans.BTransport

/-! # Reduction of any signed frame to the standard type B term -/

noncomputable section

namespace BMSZ.Counting.CartanB
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical

variable {B G T A I J S R : Type} [Fintype T] [Fintype A]

namespace Assignment

theorem match_counts [Fintype I] [Fintype J] (S R : Type)
    (x : Assignment T A) (y : Assignment I J) (p : T ≃ I) (q : A ≃ J)
    (ht : x.t₁ = y.t₁) (hc : x.c = y.c) (hd : x.d = y.d) :
    ∃ w : RealWeyl I J S R, w • x.reindex p.symm q.symm = y := by
  let z := x.reindex p.symm q.symm
  obtain ⟨he,hf,hg⟩ := x.reindex_counts p.symm q.symm
  have hb : z.badCount = y.badCount := by
    unfold z badCount
    rw [he,hf,hg,ht,hc,hd]
  obtain ⟨w,hw⟩ := (Choice.same_orbit S R (b := y.badCount) ⟨z,hb⟩ ⟨y,rfl⟩).mpr
    (Subtype.ext (Prod.ext (hf.trans hc) (hg.trans hd)))
  exact ⟨w,congrArg Subtype.val hw⟩

end Assignment

namespace Frame

variable {s r s' r' t u c d l : ℕ}
  {e : B ⊕ G ≃ Axes T A (Fin s) (Fin r)}
  [Fintype B] [Fintype G]

theorem to_standard (v : Frame e)
    (a : B ≃ BadAxes (Fin t) (Fin c) (Fin d))
    (b : G ≃ GoodAxes (Fin u) (Fin l) (Fin s') (Fin r'))
    (ht : v.data.t₁ = t) (hu : v.data.t₂ = u)
    (hc : v.data.c = c) (hd : v.data.d = d) (hl : v.data.a' = l)
    (hs : s = s') (hr : r = r') (w : IntegralWeyl B G) :
    v.orbitLine.induced.character w =
      (standard t u c d l s' r').orbitLine.induced.character (transport a b w) := by
  subst s' r'
  have hp : Fintype.card T = Fintype.card (Fin t ⊕ Fin u) := by
    rw [← v.data.complex_count,ht,hu,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  have hq : Fintype.card A = Fintype.card ((Fin c ⊕ Fin d) ⊕ Fin l) := by
    rw [← v.data.split_count,hc,hd,hl]
    simp
  let p := Fintype.equivOfCardEq hp
  let q := Fintype.equivOfCardEq hq
  apply orbit_character p q a b v (standard t u c d l s r) _ w
  obtain ⟨h₁,h₂,h₃⟩ := Assignment.base_counts (Fin t) (Fin u) (Fin c) (Fin d) (Fin l)
  simp only [Fintype.card_fin] at h₁ h₂ h₃
  exact Assignment.match_counts _ _ v.data _ p q
    (ht.trans h₁.symm) (hc.trans h₂.symm) (hd.trans h₃.symm)

end Frame

end BMSZ.Counting.CartanB
