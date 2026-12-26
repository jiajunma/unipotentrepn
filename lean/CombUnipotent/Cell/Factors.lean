import CombUnipotent.Cell.Combined

/-! # The integral Weyl group of the reconstructed infinitesimal character -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

noncomputable section
open scoped Classical

open DualPart.Weyl Wreath Wreath.Source

variable {b : Board} {m d : ℕ → ℕ} {N r : ℕ} {P Q : Pair}

open Roots Paired DualPart Orbit
open Analysis (Kind)

structure Component where
  b : Board
  rows : DualPart
  odd : Bool

namespace Component

def S (c : Component) := source c.b (factors c.rows) (halves c.rows 0)
abbrev I (c : Component) := c.S.K
def x (c : Component) : c.I → ℤ := coords c.b (factors c.rows) c.odd.toNat (halves c.rows 0)
def test (c : Component) := Accepted c.b (factors c.rows) (halves c.rows 0)
def count (c : Component) := cutMult c.b (factors c.rows) (halves c.rows 0)

theorem nonnegative (c : Component) (i : c.I) : 0 ≤ c.x i := (coords_bound _ _ _ _ i).1

theorem coset (c : Component) (hk : c.odd = false → c.b.k = 0) :
    Coset (1 - c.odd.toNat) c.x := by
  have h (N : ℕ) (i : (source c.b (factors c.rows) N).K) :
      coords c.b (factors c.rows) c.odd.toNat N i % 2 = ((1-c.odd.toNat : ℕ) : ℤ) := by
    induction N with
    | zero =>
      cases ho : c.odd
      · have := (zero_coord c.b (factors c.rows) 0 0).mp ⟨i,rfl⟩
        rw [hk ho] at this
        contradiction
      · rfl
    | succ N ih =>
      change (source c.b (factors c.rows) N).K ⊕ Fin (factors c.rows N) at i
      cases i with
      | inl j => exact ih j
      | inr j =>
        change blockValue c.odd.toNat N % 2 = _
        cases c.odd <;> simp [blockValue]; omega
  exact h _

theorem odd_stab (c : Component) :
    (∃ g ∈ stabilizer c.x, SignedPerm.parity g = -1) ↔ 0 < c.b.k :=
  odd_stabilizer _ _ _ _

end Component

def Bpart (xs : DualPart) (s : Kind) : Component :=
  ⟨badBoard (bad xs s) s,doubleRows (bad xs s),Bad.odd s⟩

def Gpart (xs : DualPart) (s : Kind) : Component :=
  ⟨goodBoard (good xs s) (root s),good xs s,oddRows (root s)⟩

def infinitesimal (xs : DualPart) (s : Kind) : ((Bpart xs s).I ⊕ (Gpart xs s).I) → ℤ :=
  Sum.elim (Bpart xs s).x (Gpart xs s).x

variable {xs : DualPart} {s : Kind}

theorem full_spectrum (h : DualOrbit xs (root s)) :
    IsSpectrum (extra (root s)) (infinitesimal xs s) (diagram xs h.sorted) :=
  IsSpectrum.combine h
    (bad_spectrum (fun x hx ↦ (h.gl x hx).1) (Bad.valid_gl h)) (good_spectrum h.good)

theorem B_coset (xs : DualPart) (s : Kind) :
    Coset (goodBit 0 (.classical s)) (Bpart xs s).x := by
  have h := (Bpart xs s).coset (by simp [Bpart,badBoard]; intro h; simp [h])
  have he : 1 - (Bpart xs s).odd.toNat = goodBit 0 (.classical s) := by cases s <;> rfl
  rwa [he] at h

theorem G_coset (xs : DualPart) (s : Kind) :
    Coset (1-goodBit 0 (.classical s)) (Gpart xs s).x :=
  (Gpart xs s).coset (by simp [Gpart,goodBoard]; intro h; simp [h])

theorem integral_group (xs : DualPart) (s : Kind) :
    integralW (ambient (.classical s)) (infinitesimal xs s) =
      product (Bpart xs s).I (Gpart xs s).I (badType (.classical s)) (goodIntegral (.classical s)) :=
  eq_6_22 _ _ (B_coset xs s) (G_coset xs s)

theorem actual_stab (xs : DualPart) (s : Kind) :
    weightStab (ambient (.classical s)) (infinitesimal xs s) =
      ((weightStab (badType (.classical s)) (Bpart xs s).x).prod
       (weightStab (goodIntegral (.classical s)) (Gpart xs s).x)).map blocks := by
  rw [infinitesimal,weight_split _ (B_coset xs s) (G_coset xs s) (by omega),
    eq_6_20,eq_6_21]

end

end BMSZ.Counting.Symbols
