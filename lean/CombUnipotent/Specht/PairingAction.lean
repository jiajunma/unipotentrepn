import CombUnipotent.Specht.PairingSize

/-! # Permutation representation on matchings and constant words -/

noncomputable section

namespace BMSZ.Counting.Matching
open Pieri
open OAI.Saxl Finset
open scoped Classical
variable {P Q R S : YoungDiagram} {a b n : ℕ}

open Equiv Representation
variable {d : ℕ}

theorem twice (m : Pairing n) (k : Fin n) : m.val (m.val k) = k :=
  DFunLike.congr_fun m.prop.1 k

def move (m : Pairing n) (g : Perm (Fin n)) : Pairing n :=
  ⟨g⁻¹ * m.val * g,by
    constructor
    · calc
        _ = g⁻¹ * (m.val * m.val) * g := by
            simp only [mul_assoc, mul_inv_cancel_left]
        _ = 1 := by rw [m.prop.1]; group
    · intro k h
      apply m.prop.2 (g k)
      simpa using congrArg g h⟩

@[simp] theorem move_one (m : Pairing n) : move m 1 = m := Subtype.ext (by simp [move])

theorem move_mul (m : Pairing n) (g h : Perm (Fin n)) :
    move m (g*h) = move (move m g) h := Subtype.ext (by simp [move,mul_assoc])

theorem move_transitive (m m' : Pairing n) : ∃ g, move m g = m' := by
  obtain ⟨g,hg⟩ := isConj_iff.mp (conjugate m m')
  exact ⟨g⁻¹,Subtype.ext (by simpa [move] using hg)⟩

def action (n : ℕ) : Representation ℂ (Perm (Fin n)) (Pairing n → ℂ) where
  toFun g :=
    { toFun F m := F (move m g)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := LinearMap.ext fun F ↦ funext fun m ↦ congrArg F (move_one m)
  map_mul' g h := LinearMap.ext fun F ↦ funext fun m ↦ congrArg F (move_mul m g h)

def Constant (m : Pairing n) (a : Fin n → Fin d) := ∀ k, a (m.val k) = a k

theorem move_constant (m : Pairing n) (g : Perm (Fin n)) (a : Fin n → Fin d) :
    Constant m a ↔ Constant (move m g) (a ∘ g) := by
  simp only [Constant,move,Function.comp_apply,Perm.mul_apply]
  constructor
  · intro h k
    simpa using h (g k)
  · intro h k
    simpa using h (g⁻¹ k)

/-- A word contributes to a matching if it is constant on every pair. -/
def readPairs (n d : ℕ) : (wordRep n d).IntertwiningMap (action n) where
  toFun x m := ∑ a, if Constant m a then x a else 0
  map_add' x y := by
    funext m
    simp only [Pi.add_apply,← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    split <;> simp
  map_smul' c x := by
    funext m
    simp [mul_sum]
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    funext m
    change (∑ a, if Constant m a then x (a ∘ g) else 0) =
      ∑ a, if Constant (move m g) a then x a else 0
    apply Fintype.sum_equiv (wordPerm n d g)
    intro a
    change _ = if Constant (move m g) (a ∘ g) then x (a ∘ g) else 0
    rw [← move_constant]

theorem read_single (m : Pairing n) (a : Fin n → Fin d) :
    readPairs n d (Pi.single a 1) m = if Constant m a then 1 else 0 := by
  change (∑ b, if Constant m b then (Pi.single a (1:ℂ)) b else 0) = _
  rw [sum_eq_single a] <;> simp_all

end BMSZ.Counting.Matching
