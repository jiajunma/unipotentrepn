import CombUnipotent.Symmetric.MarkedInvolution

/-! # Classification of marked involutions by the two multiplicities of single letters -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Equiv Sum Paired
open scoped Classical

variable {n : ℕ} (x : Marked n)

/-- Retain one endpoint of each pair. The order is only used to make this choice. -/
abbrev Start := { i : Fin n // i < x.partner i }

abbrev Solo (b : Bool) := { i : Fin n // x.partner i = i ∧ x.plus i = b }

abbrev Parts (I J K : Type) := (Doubled I ⊕ J) ⊕ K

def read : Parts x.Start (x.Solo false) (x.Solo true) → Fin n
  | .inl (.inl (i, false)) => i.val
  | .inl (.inl (i, true)) => x.partner i.val
  | .inl (.inr j) => j.val
  | .inr k => k.val

def index (i : Fin n) : Parts x.Start (x.Solo false) (x.Solo true) :=
  if h : i < x.partner i then inl (inl (⟨i, h⟩, false))
  else if h' : x.partner i < i then
    inl (inl (⟨x.partner i, by rwa [x.twice i]⟩, true))
  else if hb : x.plus i = true then inr ⟨i, by omega, hb⟩
  else inl (inr ⟨i, by omega, Bool.eq_false_iff.mpr hb⟩)

def letters : Parts x.Start (x.Solo false) (x.Solo true) ≃ Fin n where
  toFun := x.read
  invFun := x.index
  left_inv := by
    rintro ((⟨⟨i, h⟩, _|_⟩|⟨j, hj, hb⟩)|⟨k, hk, hc⟩)
    · simp [read, index, h]
    · simp [read, index, x.twice i, h, not_lt_of_ge h.le]
    · simp [read, index, hj, hb]
    · simp [read, index, hk, hc]
  right_inv i := by
    unfold index
    split
    · rfl
    split
    · exact x.twice i
    split <;> rfl

theorem total :
    2 * Fintype.card x.Start + Fintype.card (x.Solo false) + Fintype.card (x.Solo true) = n := by
  simpa [Parts, Doubled, mul_comm] using Fintype.card_congr x.letters

def profile : Profile n :=
  ⟨Fintype.card x.Start, Fintype.card (x.Solo false), by have := x.total; omega⟩

theorem profile_d : x.profile.d = Fintype.card (x.Solo true) := by
  have he := x.total
  unfold Profile.d Profile.mid profile
  dsimp
  omega

theorem profile_eq (p : Profile n) (hc : Fintype.card (x.Solo false) = p.c)
    (hd : Fintype.card (x.Solo true) = p.d) : x.profile = p := by
  have ht : x.profile.t = p.t := by
    have := x.total
    have := p.total
    change Fintype.card x.Start = _
    omega
  have hc' : x.profile.c = p.c := hc
  cases he : x.profile with
  | mk t c h =>
    rw [he] at ht hc'
    cases p
    simp only at ht hc'
    subst t c
    rfl

theorem profile_move (g : S n) : (g • x).profile = x.profile := by
  have h : g • x = g • x := rfl
  have e (b : Bool) : Fintype.card ((g • x).Solo b) = Fintype.card (x.Solo b) := by
    symm
    apply Fintype.card_congr
    exact g.subtypeEquiv fun i ↦ by
      rw [fixed_iff x _ h i, ((x.move_iff _ g).mp h).2]
  exact profile_eq _ _ (e false) ((e true).trans x.profile_d.symm)

theorem pair_unmarked {i : Fin n} (h : x.partner i ≠ i) : x.plus i = false :=
  Bool.eq_false_iff.mpr (fun hi ↦ h (x.single i hi))

def other {I J K : Type} : Parts I J K → Parts I J K
  | .inl (.inl (i, b)) => inl (inl (i, !b))
  | .inl (.inr j) => inl (inr j)
  | .inr k => inr k

theorem partner_read (a : Parts x.Start (x.Solo false) (x.Solo true)) :
    x.partner (x.letters a) = x.letters (other a) := by
  rcases a with ((⟨i, _|_⟩|j)|k)
  · rfl
  · exact x.twice i.val
  · exact j.prop.1
  · exact k.prop.1

theorem plus_read (a : Parts x.Start (x.Solo false) (x.Solo true)) :
    x.plus (x.letters a) = a.isRight := by
  rcases a with ((⟨i, _|_⟩|j)|k)
  · exact x.pair_unmarked (ne_of_gt i.prop)
  · exact x.pair_unmarked (i := x.partner i.val) (by rw [x.twice i.val]; exact i.prop.ne)
  · exact j.prop.2
  · exact k.prop.2

end BMSZ.Counting.Symmetric.Marked
