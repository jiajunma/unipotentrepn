import CombUnipotent.Specht.RestrictedD

/-! # One even-group test per unordered metaplectic label -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open DualPart DualPart.Weyl Pieri Orbit

def orderTestEquiv (S : Source) {a : Sym2 YoungDiagram} (p : Orderings a) (i : Branch) :
    Fin (S.evenTest p.val.1 p.val.2 i) ≃
      Σ q : Orderings a, Fin (S.mult q.val.1 q.val.2) := by
  obtain ⟨p,hp⟩ := p
  change forgetOrder p = a at hp
  subst a
  change Fin (S.evenTest p.1 p.2 i) ≃ _
  by_cases hd : p.1 = p.2
  · have hs := (Nat.card_eq_one_iff_unique.mp (order_diag hd)).1
    letI : Unique (Orderings (forgetOrder p)) := ⟨⟨⟨p,rfl⟩⟩,fun a ↦ hs.allEq _ _⟩
    apply Fintype.equivOfCardEq
    rw [Fintype.card_fin,Source.even_test_eq,ite_eq_left hd,add_zero,Fintype.card_sigma,
      Fintype.sum_unique,Fintype.card_fin]
    rfl
  · letI := Fintype.ofEquiv Bool (twoOrders hd)
    apply Fintype.equivOfCardEq
    rw [Fintype.card_fin,Source.even_test_eq,ite_eq_right hd,Fintype.card_sigma,
      ← Equiv.sum_comp (twoOrders hd),Fintype.sum_bool,Fintype.card_fin,Fintype.card_fin,add_comm]
    rfl

def representative {xs : DualPart} (a : Classes xs) : Orderings a.val :=
  ⟨shapes xs .M a.prop.choose.val,a.prop.choose_spec⟩

abbrev EvenM (xs : DualPart) (i : Branch) (z : Signs) :=
  Σ a : Classes xs, EvenAt .M (representative a).val.1 (representative a).val.2 i z

def shuffleOrders (a : Sym2 YoungDiagram) (z : Signs) :
    {x : Σ k : Parameters .M, Σ q : Orderings a, Fin ((datum .M k).mult q.val.1 q.val.2)
      // classicalSign .M x.1 = z} ≃
      Σ q : Orderings a, OrderedAt .M q.val.1 q.val.2 z where
  toFun x := ⟨x.val.2.1,⟨⟨x.val.1,x.val.2.2⟩,x.prop⟩⟩
  invFun x := ⟨⟨x.2.val.1,⟨x.1,x.2.val.2⟩⟩,x.2.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl

def evenMEquiv (xs : DualPart) (i : Branch) (z : Signs) :
    EvenM xs i z ≃ ClassTerms xs z :=
  Equiv.sigmaCongrRight fun a ↦
    ((Equiv.sigmaCongrRight fun k ↦ orderTestEquiv (datum .M k) (representative a) i).subtypeEquiv
      fun _ ↦ Iff.rfl).trans (shuffleOrders a.val z)

end BMSZ.Counting.Wreath
