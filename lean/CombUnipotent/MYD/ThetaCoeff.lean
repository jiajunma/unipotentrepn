import CombUnipotent.MYD.ThetaCoeffThreshold
import CombUnipotent.MYD.MarkedProductSupport
import CombUnipotent.Orbit.RealShape

/-! # Closed injectivity tests for an ordinary lift of arbitrary defect

These are tests on one integral map between two fibres over prescribed
real forms. They are separate from the injectivity criterion for the
whole label recursion.
-/

noncomputable section
namespace BMSZ.Orbit.MYD.Theta
open SYD _root_.ILS
variable {γ : RootType} {xs : DualPart} {w z : Signs}

theorem halfArea_addFirst (δ : ℕ) (xs : DualPart) :
    halfArea (DualPart.addFirst δ xs) = halfArea xs := by
  cases xs with
  | nil => simp [DualPart.addFirst,halfArea]; split <;> rfl
  | cons x xs => cases xs <;> rfl

/-- In C and M emptiness of the source depends only on the even columns
of the target tail and the two entries of the source signature. -/
theorem cm_source_nonempty (hm : γ = .C ∨ γ = .M) (hp : Partition false xs)
    (hl : xs.tail.sum ≤ w.1+w.2) :
    (sourceFibre γ xs w).Nonempty ↔ halfArea xs.tail ≤ min w.1 w.2 := by
  let ys := DualPart.momentDescent xs (w.1+w.2)
  have hq : quaternionic (ordinary γ).dual = false := by rcases hm with rfl|rfl <;> rfl
  have hw : RowOK (ordinary γ).dual w := by
    rcases hm with rfl|rfl <;> simp [RowOK,ordinary,BMSZ.Analysis.Kind.dual,oddFree,quaternionic]
  have hy : Partition (orthogonal (ordinary γ).dual) ys := by
    have ho : orthogonal (ordinary γ).dual = true := by rcases hm with rfl|rfl <;> rfl
    refine ⟨addFirst_sorted hp.sorted.pairwise.tail.sortedGE _,?_⟩
    rw [ho]
    change DualPart.PairParity (DualPart.addFirst _ xs.tail).tail
    rw [tail_addFirst]
    exact pair_tail_tail hp.parity
  have hh : w.1 + w.2 = ys.sum := by
    rw [show ys = DualPart.addFirst (w.1+w.2-xs.tail.sum) xs.tail from rfl,DualPart.sum_addFirst]
    omega
  have hu : halfArea ys = halfArea xs.tail := halfArea_addFirst _ _
  have hb := signature_exists_iff hy hw hh
  rw [hu] at hb
  simp only [hq,Bool.false_eq_true,false_implies,and_true,Prod.le_def,eqPair] at hb
  rw [le_min_iff,← hb]
  constructor
  · rintro ⟨_,E,ht,he,hz,_⟩
    obtain ⟨G,hg,hc,hp⟩ := BMSZ.MarkedCount.normalize ht.signed he
    exact ⟨G,hg,hc,(fc_sig_congr hp).2.trans hz⟩
  · rintro ⟨F,ht,hc,hz⟩
    exact ⟨_,positive F,positive_typed ht,fun i ↦ by rw [positive_unmark,hc],
      by rw [positive_unmark,hz],rfl⟩

theorem cm_injOn_threshold (hm : γ = .C ∨ γ = .M) (hp : Partition false xs)
    (hr : RowOK (ordinary γ) z) (hz : z.1+z.2 = xs.sum) (hl : xs.tail.sum ≤ w.1+w.2) :
    let δ := w.1 + w.2 - xs.tail.sum
    Set.InjOn (cm γ (γ.cmExponent (intPair w)) δ (diagonal xs))
      (Submodule.span ℤ (sourceFibre γ xs w) : Set MarkedCycle) ↔
      w.1+w.2 = xs.tail.sum ∨ min w.1 w.2 < halfArea xs.tail := by
  have hu := cm_injOn_iff hm hp hr hz w
  dsimp only at hu ⊢
  rw [hu,← Set.not_nonempty_iff_eq_empty,
    cm_source_nonempty hm hp hl]
  omega

/-- The two tests use only the target columns and the two ordered signatures. -/
theorem ordinary_injOn_criterion (hp : Partition (orthogonal (ordinary γ)) xs)
    (hw : RowOK (ordinary γ).dual w) (hr : RowOK (ordinary γ) z)
    (hz : z.1+z.2 = xs.sum) (hl : xs.tail.sum ≤ w.1+w.2) :
    let δ := w.1 + w.2 - xs.tail.sum
    let f := if γ = .C ∨ γ = .M then cm γ (γ.cmExponent (intPair w)) δ (diagonal xs)
      else bdCorrected γ z.1 z.2 (δ/2)
    Set.InjOn f (Submodule.span ℤ (sourceFibre γ xs w) : Set MarkedCycle) ↔
      if γ = .C ∨ γ = .M then w.1+w.2 = xs.tail.sum ∨ min w.1 w.2 < halfArea xs.tail
      else second xs + halfArea xs.tail ≤ min z.1 z.2 := by
  dsimp only
  split
  · next hm =>
    exact cm_injOn_threshold hm (by rcases hm with rfl|rfl <;> exact hp) hr hz hl
  · next hn =>
    have ho : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D := by cases γ <;> simp_all
    exact bd_injOn_threshold ho (by rcases ho with rfl|rfl|rfl <;> exact hp) hw hz hl

end BMSZ.Orbit.MYD.Theta
