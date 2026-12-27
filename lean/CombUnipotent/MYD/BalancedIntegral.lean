import CombUnipotent.MYD.SignatureSeparation

/-! # Separation of the two branches of a balanced lift

Truncations may both be zero. Equality of their descent-signature sets
does not imply that either has a surviving term.
-/

noncomputable section
namespace BMSZ.Orbit.MYD
open BMSZ.Analysis SYD _root_.ILS _root_.ACResult
open scoped Classical

variable {v w : MarkedCycle} {s : Kind} {p : Signs}
  {a b : ℤ × ℤ} {xs : DualPart} {γ : RootType} {j : ℤ}

/-- Distinct descent signatures already separate the underlying signed supports. -/
theorem apart_of_descent (h : Disjoint (descentSigns v) (descentSigns w)) : Apart v w := by
  intro x hx y hy he
  have hg : descentSignAt x = descentSignAt y :=
    congrArg (fun z : SYD.Point ↦ intPair (sig (Classical.choose z.property).tail)) he
  exact Finset.disjoint_left.mp h (mem_descentSigns.mpr ⟨x,hx,hg⟩)
    (mem_descentSigns.mpr ⟨y,hy,rfl⟩)

/-- Equation (11.30) for any pair of distinct absolute cuts. -/
theorem cmCut_disjoint (hv : v ∈ fibreSpan s xs p) (ha : absPair a ≠ absPair b) (j : ℤ) :
    Disjoint (descentSigns (cmCut a j v)) (descentSigns (cmCut b j v)) := by
  refine Finset.disjoint_left.mpr ?_
  intro z hz hw
  have h := (Finset.mem_singleton.mp (cmCut_signed hv a j hz)).symm.trans
    (Finset.mem_singleton.mp (cmCut_signed hv b j hw))
  have he : intPair (absPair a) = intPair (absPair b) := sub_right_inj.mp h
  apply ha
  simpa using congrArg absPair he

theorem cmCut_apart (hv : v ∈ fibreSpan s xs p) (j : ℤ) :
    Apart (cmCut (1,0) j v) (cmCut (0,1) j v) :=
  apart_of_descent (cmCut_disjoint hv (by decide) j)

theorem balanced_formula (γ : RootType) (j : ℤ) (v : MarkedCycle) :
    Theta.cm γ j 1 0 v = cmCut (1,0) j v + cmCut (0,1) j v := by
  have he : Augment.marked (ordinary γ) (0,0) = linearAugment (0,0) := by
    have hh : Augment.Legal (ordinary γ) (0,0) :=
      (Augment.legal_double _ (0,0)).mpr (ok_zero _)
    rw [Augment.marked,ite_eq_left hh]
    rfl
  simp only [Theta.cm,Theta.split_one,he,LinearMap.comp_apply,LinearMap.add_apply,map_add,cmCut]

theorem balanced_support (hv : v ∈ fibreSpan s xs p) (γ : RootType) (j : ℤ) :
    (Theta.cm γ j 1 0 v).support =
      (cmCut (1,0) j v).support ∪ (cmCut (0,1) j v).support := by
  rw [balanced_formula, support_add_disjoint (cmCut_apart hv j).disjoint]

/-- The precise nonvanishing condition in (11.31), for virtual cycles. -/
theorem balanced_ne_zero (hv : v ∈ fibreSpan s xs p) (γ : RootType) (j : ℤ) :
    Theta.cm γ j 1 0 v ≠ 0 ↔ cmCut (1,0) j v ≠ 0 ∨ cmCut (0,1) j v ≠ 0 := by
  simp only [← Finsupp.support_nonempty_iff,balanced_support hv,Finset.union_nonempty]

theorem balanced_descentSigns (hv : v ∈ fibreSpan s xs p) (γ : RootType) (j : ℤ) :
    descentSigns (Theta.cm γ j 1 0 v) =
      (if cmCut (1,0) j v = 0 then ∅ else {((p.1 : ℤ)-1,(p.2 : ℤ))}) ∪
      (if cmCut (0,1) j v = 0 then ∅ else {((p.1 : ℤ),(p.2 : ℤ)-1)}) := by
  have he (a : ℤ × ℤ) :
      descentSigns (cmCut a j v) =
      (if cmCut a j v = 0 then ∅ else {intPair p - intPair (absPair a)}) := by
    split
    · next hz => exact (descentSigns_empty _).mpr hz
    · next hn => exact descentSigns_singleton hn (fun _ ↦ cmCut_descent hv)
  rw [descentSigns,balanced_support hv,Finset.image_union]
  change descentSigns (cmCut (1,0) j v) ∪ descentSigns (cmCut (0,1) j v) = _
  rw [he,he]
  simp [intPair,absPair,Prod.mk_sub_mk]

end BMSZ.Orbit.MYD
