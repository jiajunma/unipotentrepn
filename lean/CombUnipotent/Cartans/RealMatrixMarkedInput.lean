import CombUnipotent.Cartans.RealMatrixMarkedTable

/-! # Construction of a preferred normalized volume for every orthogonal space of the given rank -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeDModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Regular CartanD CartanD.Langlands
open Cartans Orbit Symbols Continuation
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {p q : ℕ} {xs : DualPart} {K : Type} [Group K]

open FormData CartanSp

def initialShape (p q : ℕ) (hp : Even (p+q)) : Shape p q := by
  rw [Nat.even_iff] at hp
  exact ⟨0,p%2,q/2,p/2,by omega,by omega⟩

theorem input_exists (h : DualOrbit xs (root .D)) (hz : Form xs .D (p,q)) (he : C.ε = 1)
    (hd : C.d = 1) (hs : C.gradingSignature = (p,q)) : Nonempty (Input C p q xs) := by
  have hp : Even (p+q) := by
    rw [CartanD.total h hz rfl,two_mul]
    exact ⟨_,rfl⟩
  let x := initialShape p q hp
  obtain ⟨_,_,hx⟩ := Regular.TypeD.exists_in he hd hs x
  obtain ⟨a⟩ := position_iff.mp hx
  exact ⟨he,hd,hs,volume a (chamber (ordersD h hz x))⟩

variable {s : Analysis.Kind} {z : Signs} (h : DualOrbit xs (root s))
  (D : K ≃* integralPair xs s) (hz : Form xs s z) (hs : s = .D)
  (d : Input C z.1 z.2 xs)

def givenTable : OrbitTable K := by
  subst s
  obtain ⟨p,q⟩ := z
  exact orientedTable D (ordersD h hz) d

theorem given_geometry (i : Branch) :
    Nonempty ((givenTable h D hz hs d).Geometry (finiteTable h i D hz)) := by
  subst s
  obtain ⟨p,q⟩ := z
  exact geometric D (ordersD h hz) d

end BMSZ.Counting.RealMatrix.TypeDModel
