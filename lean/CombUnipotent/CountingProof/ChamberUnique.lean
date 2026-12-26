import CombUnipotent.CountingProof.ChamberSort

/-! # Uniqueness and the two possible metaplectic representatives -/

noncomputable section

namespace BMSZ.Counting.Roots
open Equiv SignedPerm
open scoped Classical
variable {I J : Type}

open Dynkin Paired
variable {n : ℕ} {x y z : Fin n → ℤ} {t : Dynkin}

theorem antitone_unique (hx : Antitone x) (hy : Antitone y)
    (π : Perm (Fin n)) (h : ∀ i, y (π i) = x i) : x = y := by
  have he : y ∘ π = x := funext h
  have hx' : Antitone (y ∘ π) := he.symm ▸ hx
  rw [← he]
  exact Tuple.unique_monotone (α := ℤᵒᵈ) (f := y) (σ := π) (τ := 1) hx' hy

theorem Chamber.sorted (h : Chamber t (· < ·) x) : Antitone x :=
  antitone_iff_forall_lt.mpr fun _ _ hij ↦ h.diff hij

theorem Chamber.sorted_abs (h : Chamber t (· < ·) x) (ht : t ≠ A) :
    Antitone (magnitude x) := by
  apply antitone_iff_forall_lt.mpr
  intro i j hij
  have := h.diff hij
  have := h.add ht hij
  unfold magnitude
  omega

theorem Chamber.nonneg (h : Chamber t (· < ·) x) (ht : t ≠ A) {i j : Fin n} (hij : i < j) :
    0 ≤ x i := by
  have := h.diff hij
  have := h.add ht hij
  omega

theorem equal_abs {u : Dynkin} (hx : Chamber t (· < ·) x) (hy : Chamber t (· < ·) y)
    (ht : t ≠ A) (h : Conjugate u x y) : magnitude x = magnitude y := by
  obtain ⟨g,_,hg⟩ := h
  exact antitone_unique (hx.sorted_abs ht) (hy.sorted_abs ht) g.π
    fun i ↦ congrArg (Int.ofNat) (hg.abs i)

theorem eq_or_last {u : Dynkin} (hx : Chamber D (· < ·) x) (hy : Chamber D (· < ·) y)
    (h : Conjugate u x y) : y = x ∨ y = adjust x := by
  cases n with
  | zero => exact Or.inl (funext (fun i ↦ Fin.elim0 i))
  | succ n =>
    have hm := equal_abs hx hy (by decide) h
    have he (i) : y i = x i ∨ y i = -x i := by
      have := congrFun hm i
      unfold magnitude at this
      omega
    have hpos (i : Fin (n+1)) (hi : i ≠ Fin.last n) : y i = x i := by
      have := hx.nonneg (by decide) (Fin.lt_last_iff_ne_last.mpr hi)
      have := hy.nonneg (by decide) (Fin.lt_last_iff_ne_last.mpr hi)
      have := he i
      omega
    rcases he (Fin.last n) with hl|hl
    · left
      exact funext fun i ↦ if hi : i = Fin.last n then hi.symm ▸ hl else hpos i hi
    · right
      funext i
      by_cases hi : i = Fin.last n
      · subst i; simpa [adjust,reflectAt] using hl
      simp [adjust,reflectAt,hi,hpos i hi]

theorem unique_D (hx : Chamber D (· < ·) x) (hy : Chamber D (· < ·) y)
    (h : Conjugate D x y) : x = y := by
  rcases eq_or_last hx hy h with he|he
  · exact he.symm
  subst y
  cases n with
  | zero => rfl
  | succ n =>
    by_cases hz : x (Fin.last n) = 0
    · funext i
      by_cases hi : i = Fin.last n <;> simp [adjust,reflectAt,hi,hz]
    have hn (i) : x i ≠ 0 := by
      have hh := hx.sorted_abs (by decide) (Fin.le_last i)
      unfold magnitude at hh
      omega
    obtain ⟨g,hg,hs⟩ := h
    have hf := (reflect_sends (Fin.last n) x).inv.mul hs
    have hh := stabilizer_even hn (show _ ∈ stabilizer x from hf)
    have hflip : (SignedPerm.flip (Fin.last n))⁻¹ ∈ even (Fin (n+1)) :=
      ((even _).mul_mem_cancel_right hg).mp hh
    have hm := (even _).inv_mem hflip
    norm_num [mem_even] at hm

theorem chamber_unique (hx : Chamber t (· < ·) x) (hy : Chamber t (· < ·) y)
    (h : Conjugate t x y) : x = y := by
  by_cases ht : t = A
  · subst t
    obtain ⟨_,⟨π,rfl⟩,hπ⟩ := h
    apply antitone_unique hx.sorted hy.sorted π
    intro i
    simpa using hπ i
  by_cases hd : t = D
  · subst t; exact unique_D hx hy h
  have ha : axes t := by cases t <;> simp_all [axes]
  funext i
  have := hx.single ha i
  have := hy.single ha i
  have hm := congrFun (equal_abs hx hy ht h) i
  unfold magnitude at hm
  omega

end BMSZ.Counting.Roots
