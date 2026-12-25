import CombUnipotent.CountingProof.InnerGrid
import CombUnipotent.CountingProof.OddExchange

/-! # Raising the cropped painting after erasure -/

namespace DualPart.OddSwap
open ShapeShiftC

variable {A : Chain} {p q p' q' : ℕ → ℕ} {X Y i j : ℕ}

namespace Chain

def crop (A : Chain) (p : ℕ → ℕ) : Grid := fun i j ↦
  cell (A.t (j+1)) (A.r (j+1)) (A.c (j+1)) (p (j+1)) i

theorem crop_one (hp : p 1 = X+1) (i : ℕ) :
    A.crop p i 0 = (A.window 0).inner.first X i := by
  simp [crop,window,Inner.first,hp]

theorem crop_two (A : Chain) (p q : ℕ → ℕ) (i : ℕ) :
    A.crop p i 1 = (A.window 0).inner.second (A.edge q 0) (p 2) i := rfl

end Chain

theorem Window.next_correct (W : Window) :
    (W.correct X).inner.nextR = W.inner.nextR := by
  unfold Window.correct
  split_ifs <;> rfl

namespace Exchange

theorem raise_erased (r : Exchange p q p' q' 0 X Y) (h : A.Valid p q) :
    (((r.erase A).window 0).inner.raise X Y) = ((A.window 0).correct X).inner := by
  have hv := (Window.correct_free r.lt (Chain.fits_window h r.srcP r.srcQ)).2
  rw [erase,Chain.window_patch]
  exact Inner.raise_lower r.lt (r.small_src h) hv

theorem up_zero (r : Exchange p q p' q' 0 X Y) (h : A.Valid p q) (i : ℕ) :
    up ((r.erase A).crop p') Y X i 0 = ((A.window 0).correct X).inner.first X i := by
  have hv := r.erase_valid h
  have ha := (Chain.fits_window hv r.dstP r.dstQ).2.1
  rw [Inner.up_first ha (r.small_dst hv) r.lt (Chain.crop_one r.dstP)
    (Chain.crop_two (r.erase A) p' q' Y),r.raise_erased h]

theorem up_one (r : Exchange p q p' q' 0 X Y) (h : A.Valid p q) (i : ℕ) :
    up ((r.erase A).crop p') Y X i 1 = A.crop p i 1 := by
  have hv := r.erase_valid h
  have ha := (Chain.fits_window hv r.dstP r.dstQ).2.1
  rw [Inner.up_second ha (r.small_dst hv) (Chain.crop_two (r.erase A) p' q'),r.raise_erased h,
    r.left 2 (by decide),Chain.crop_two A p q,Inner.second,Inner.second,Window.next_correct]
  rw [erase,Chain.edge_patch r.toFixed]

theorem up_succ (r : Exchange p q p' q' 0 X Y) (h : A.Valid p q) (i j : ℕ) :
    up ((r.erase A).crop p') Y X i (j+1) = A.crop p i (j+1) := by
  cases j with
  | zero => exact r.up_one h i
  | succ j =>
    simp [up,patch,Chain.crop,erase,Chain.patch,r.left (j+3) (by omega)]

end Exchange
end DualPart.OddSwap
