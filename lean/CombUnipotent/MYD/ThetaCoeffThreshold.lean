import CombUnipotent.MYD.ThetaCoeffBound
import CombUnipotent.Orbit.SignatureRange

/-! # Sharp signature threshold for injectivity of a B or D lift -/

namespace BMSZ.Orbit.SYD
open BMSZ.Analysis
variable {s : Kind} {xs : DualPart}

/-- On a balanced source shape the bound has a direct column formula. -/
theorem fcBound_area {xs : DualPart} (ho : oddFree s = false) (hp : Partition false xs) :
    xs.sum / 2 + fcBound s xs = first xs + halfArea xs := by
  match xs with
  | [] => rfl
  | [x] =>
    have hx : x % 2 = 0 := hp.parity
    simp [fcBound,headBound,ho,halfArea]; omega
  | x :: y :: xs =>
    have ha : x % 2 = y % 2 := hp.parity.1
    obtain ⟨h₁,h₂⟩ := sorted_cons.mp hp.sorted
    rw [first_cons] at h₁
    obtain ⟨h₃,h₄⟩ := sorted_cons.mp h₂
    have ih := fcBound_area (xs := xs) ho ⟨h₄,hp.parity.2⟩
    have hu := pair_sum_even (xs := xs) hp.parity.2
    rw [fcBound,fcBound,dual_dual]
    simp only [headBound,oddFree_dual,ho,Bool.false_eq_true,ite_false,Bool.not_false,
      ite_true,first_cons,halfArea,List.sum_cons]
    omega

end BMSZ.Orbit.SYD

namespace BMSZ.Orbit.MYD.Theta
open SYD _root_.ILS
variable {γ : RootType} {xs : DualPart} {w z : Signs}

/-- The threshold is the second column plus the sum of the third,
fifth and subsequent odd columns. The defect drops out. -/
theorem bd_injOn_threshold (ho : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D)
    (hp : Partition true xs) (hw : RowOK (ordinary γ).dual w) (hz : z.1+z.2 = xs.sum)
    (hl : xs.tail.sum ≤ w.1+w.2) :
    let k := (w.1+w.2-xs.tail.sum)/2
    Set.InjOn (bdCorrected γ z.1 z.2 k) (Submodule.span ℤ (sourceFibre γ xs w) : Set MarkedCycle) ↔
      second xs + halfArea xs.tail ≤ min z.1 z.2 := by
  intro k
  have h₁ : oddFree (ordinary γ).dual = false := by rcases ho with rfl|rfl|rfl <;> rfl
  have h₂ : orthogonal (ordinary γ).dual = false := by rcases ho with rfl|rfl|rfl <;> rfl
  have h₃ : quaternionic (ordinary γ).dual = false := by rcases ho with rfl|rfl|rfl <;> rfl
  have hu : w.1 = w.2 := by rcases ho with rfl|rfl|rfl <;> exact hw
  have ht : Partition false xs.tail := ⟨hp.sorted.pairwise.tail.sortedGE,hp.parity⟩
  have ha := pair_sum_even (xs := xs.tail) hp.parity
  have hk : w.1+w.2 = xs.tail.sum + 2*k := by unfold k; omega
  have hm : DualPart.momentDescent xs (w.1+w.2) = DualPart.addFirst (2*k) xs.tail := by
    rw [DualPart.momentDescent,show w.1+w.2-xs.tail.sum = 2*k by omega]
  have hb := fcBound_addFirst h₁ ht.sorted k
  have hh := fcBound_area h₁ ht
  rw [first_tail] at hh
  let ys := DualPart.addFirst (2*k) xs.tail
  have hsig {Y : SYD} (hy : SYD.Typed (ordinary γ).dual Y) (hs : HasShape Y ys) :
      sig Y = w := by
    have he := hy.balanced h₁
    have hd := (sig_total Y).trans (hs.size (addFirst_sorted ht.sorted _))
    rw [DualPart.sum_addFirst] at hd
    rw [Prod.ext_iff]; omega
  rw [(bd_matrix ho hp hw hz).injOn_iff]
  constructor
  · intro hi
    have hlift {Y : SYD} (hy : SYD.Typed (ordinary γ).dual Y) (hs : HasShape Y ys) :
        w.1 + (fc Y).2 ≤ z.1 + 2*k ∧ w.2 + (fc Y).1 ≤ z.2 + 2*k := by
      have hd : HasShape (positive Y).unmark ys := by rwa [positive_unmark]
      have hj : sig (positive Y).unmark = w := by rw [positive_unmark,hsig hy hs]
      have hm' : generator (positive Y) ∈ sourceFibre γ xs w :=
        ⟨_,positive_typed hy,by rwa [hm],hj,rfl⟩
      have hn := (bd_survival (z := z) ho hp.sorted (positive_typed hy) hd hj).mp (hi _ hm')
      rwa [positive_unmark] at hn
    have ht' : Partition (orthogonal (ordinary γ).dual) xs.tail := by rwa [h₂]
    obtain ⟨Y,hy,hY⟩ := ht'.signed h₃
    have hr : RowOK (ordinary γ).dual (k,k) := by simp [RowOK,h₁]
    have hs : HasShape (SYD.augment (k,k) Y) ys := by
      intro i
      rw [cols_augment,hY]
      simp only [ys,two_mul]
    obtain ⟨_,_,⟨U,hU,hU',hu'⟩,⟨V,hV,hV',hv'⟩⟩ := fcBound_spec h₃ (hy.augment_ok hr) hs
    have hq := (hlift hU hU').2
    have hv := (hlift hV hV').1
    unfold ys at hu' hv'
    omega
  · intro h E he
    obtain ⟨F,hF,hs,hf,hfe⟩ := he
    rw [← hfe]
    rw [hm] at hs
    obtain ⟨hp',hq',_⟩ := fcBound_spec h₃ hF.signed hs
    apply (bd_survival ho hp.sorted hF hs hf).mpr
    omega

end BMSZ.Orbit.MYD.Theta
