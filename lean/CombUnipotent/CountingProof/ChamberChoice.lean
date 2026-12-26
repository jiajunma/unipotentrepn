import CombUnipotent.CountingProof.ChamberUnique

/-! # Compute a dominant character and count the allowed metaplectic choices -/

noncomputable section

namespace BMSZ.Counting.Roots
open Equiv SignedPerm
open scoped Classical
variable {I J : Type}

open Dynkin Sum Paired
variable {n m : ℕ} {x : Fin n → ℤ} {y : Fin m → ℤ}

theorem unique_representative (t : Dynkin) (x : Fin n → ℤ) :
    ∃! z, Conjugate t x z ∧ Chamber t (· < ·) z := by
  refine ⟨representative t x,⟨representative_conjugate _ _,representative_chamber _ _⟩,?_⟩
  rintro z ⟨hz,hc⟩
  exact chamber_unique hc (representative_chamber _ _) (hz.symm.trans (representative_conjugate _ _))

/-- Exactly the two D-chamber choices within a C-orbit, with rank zero included. -/
theorem metaplectic_iff (x z : Fin n → ℤ) :
    Conjugate C x z ∧ Chamber D (· < ·) z ↔
      z = ordered (magnitude x) ∨ z = adjust (ordered (magnitude x)) := by
  have hc : Conjugate C x (ordered (magnitude x)) := by
    simpa [representative] using representative_conjugate C x
  constructor
  · rintro ⟨h,hz⟩
    exact eq_or_last (chamber_pos x) hz (hc.symm.trans h)
  · rintro (rfl|rfl)
    · exact ⟨hc,chamber_pos x⟩
    cases n with
    | zero => exact ⟨hc,chamber_pos x⟩
    | succ k =>
      exact ⟨hc.trans ⟨_,Subgroup.mem_top _,reflect_sends (Fin.last k) _⟩,chamber_last x⟩

/-- In positive rank the two choices genuinely differ on the good block of M. -/
theorem meta_choices (hx : Coset 1 x) :
    Nat.card {z // Conjugate C x z ∧ Chamber D (· < ·) z} = if n = 0 then 1 else 2 := by
  let a := ordered (magnitude x)
  have h : {z | Conjugate C x z ∧ Chamber D (· < ·) z} = ({a,adjust a} : Set _) :=
    Set.ext fun z ↦ metaplectic_iff x z
  change Nat.card ↥{z | Conjugate C x z ∧ Chamber D (· < ·) z} = _
  rw [h,Nat.card_coe_set_eq]
  cases n with
  | zero => simp [adjust]
  | succ k =>
    have he : a ≠ adjust a := by
      intro ha
      have hh := congrFun ha (Fin.last k)
      simp only [adjust,reflectAt,ite_true] at hh
      have hc : Coset 1 a := ((perm_sends _).mul (sign_sends x)).coset hx
      have := hc (Fin.last k)
      omega
    simp [Set.ncard_pair he]

/-- A canonical choice even when M admits a second value. -/
def choose (f : Family) (x : Fin n → ℤ) (y : Fin m → ℤ) :=
  Sum.elim (representative (badType f) x) (representative (ambient f) y)

theorem choose_spec (f : Family) (N : ℕ)
    (hx : Coset (goodBit N f) x) (hy : Coset (1-goodBit N f) y) :
    Dominant (ambient f) (Sum.Lex (· < ·) (· < ·)) (choose f x y) ∧
    Conjugate (ambient f) (Sum.elim x y) (choose f x y) := by
  apply lemma_6_6 f N hx hy (representative_conjugate _ _)
    (representative_conjugate _ _) (representative_chamber _ _)
  have h : Chamber (ambient f) (· < ·) (representative (ambient f) y) :=
    representative_chamber _ _
  cases f with
  | classical s =>
    cases s <;> try exact h
    exact ⟨h.diff,fun _ ↦ h.add (by decide),by simp [axes,goodIntegral]⟩
  | _ => exact h

end BMSZ.Counting.Roots
