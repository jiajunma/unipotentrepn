import CombUnipotent.CountingProof.PieriColumns

/-! # Quaternionic Pieri chains on the original (8.9) shapes -/

namespace BMSZ.Counting.Pieri
open LayerCuts DualPart Quaternionic
open Orbit (Signs)

variable {P Q : YoungDiagram} {n : ℕ} {xs : DualPart} {w : PPSet}

theorem strip_size (hp : Bound n P) (hq : Bound n Q) (h : Vertical P Q) :
    ∑ i : Fin n, (Q.colLen i.val - P.colLen i.val) = Q.card - P.card := by
  have he : (∑ i : Fin n, (Q.colLen i.val - P.colLen i.val)) + P.card = Q.card := by
    rw [hp.card,hq.card,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (vertical_iff.mp h _).2
  omega

theorem sign_readC (hp : Bound n P) (hq : Bound n Q) (t : CPath P Q) :
    (readC n (middleC t)).sign = signC t := by
  rw [middle_sign]
  have hb := hq.of_vertical (middleC t).prop.2
  apply Prod.ext
  · dsimp only [CStar.sign,CStar.p,readC,columns]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      strip_size hb hq (middleC t).prop.2,← hp.card]
  · dsimp only [CStar.sign,CStar.q,readC,columns]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      strip_size hp hb (middleC t).prop.1,← hp.card]

theorem sign_readD (hp : Bound (n+1) P) (hq : Bound n Q) (t : DPath P Q) :
    (readD n (middleD t)).signature = signD t := by
  simp only [DStar.signature,signD,later,columns,Finset.sum_add_distrib,
    hp.card,hq.card,Fin.sum_univ_succ (n := n),Fin.val_succ,Fin.val_zero,add_assoc]

abbrev L (xs : DualPart) (γ : RootType) (w : PPSet) := (shapes xs γ w).1
abbrev R (xs : DualPart) (γ : RootType) (w : PPSet) := (shapes xs γ w).2

theorem boundsC (h : OrbitInput xs .C) (w : PPSet) :
    Bound (heights xs).n (L xs .C w) ∧ Bound (heights xs).n (R xs .C w) :=
  ⟨fun _ hj ↦ (Prod.mk.inj ((coordinates_C h).beyond w hj)).1,
   fun _ hj ↦ (Prod.mk.inj ((coordinates_C h).beyond w hj)).2⟩

theorem boundsD (h : OrbitInput xs .D) (w : PPSet) :
    Bound ((heights xs.tail).n+1) (L xs .D w) ∧ Bound (heights xs.tail).n (R xs .D w) := by
  refine ⟨?_,fun _ hj ↦ (Prod.mk.inj ((coordinates_D h).beyond w hj)).2⟩
  rintro (_|j) hj
  · omega
  · exact (Prod.mk.inj ((coordinates_D h).beyond w (Nat.le_of_succ_le_succ hj))).1

def pieriC (h : OrbitInput xs .C) (w : PPSet) :
    CPath (L xs .C w) (R xs .C w) ≃ paintC xs w :=
  (middleEquivC _ _).trans (dataC (boundsC h w).1 (boundsC h w).2)

def pieriD (h : OrbitInput xs .D) (w : PPSet) :
    DPath (L xs .D w) (R xs .D w) ≃ paintD xs w :=
  (middleEquivD _ _).trans (dataD (boundsD h w).1 (boundsD h w).2)

theorem pieriC_sign (h : OrbitInput xs .C) (w : PPSet) (t : CPath (L xs .C w) (R xs .C w)) :
    (pieriC h w t).sign = signC t := sign_readC (boundsC h w).1 (boundsC h w).2 t

theorem pieriD_sign (h : OrbitInput xs .D) (w : PPSet) (t : DPath (L xs .D w) (R xs .D w)) :
    (pieriD h w t).signature = signD t := sign_readD (boundsD h w).1 (boundsD h w).2 t

abbrev AllC (xs : DualPart) := Σ w : Selected xs .C, CPath (L xs .C w.val) (R xs .C w.val)
abbrev AllD (xs : DualPart) := Σ w : Selected xs .D, DPath (L xs .D w.val) (R xs .D w.val)

/-- Summing over the original shape choices, at a fixed signature. -/
def allC (h : OrbitInput xs .C) (z : Signs) :
    {t : AllC xs // signC t.2 = z} ≃ {u : ExtC xs // u.2.sign = z} :=
  (Equiv.sigmaCongrRight (fun w : Selected xs .C ↦ pieriC h w.val)).subtypeEquiv fun t ↦
    (congrArg (· = z) (pieriC_sign h t.1.val t.2)).symm.to_iff

def allD (h : OrbitInput xs .D) (z : Signs) :
    {t : AllD xs // signD t.2 = z} ≃ {u : ExtD xs // u.2.signature = z} :=
  (Equiv.sigmaCongrRight (fun w : Selected xs .D ↦ pieriD h w.val)).subtypeEquiv fun t ↦
    (congrArg (· = z) (pieriD_sign h t.1.val t.2)).symm.to_iff

end BMSZ.Counting.Pieri
