import CombUnipotent.Cartans.Monomial

/-! # Comparing signed homogeneous spaces at one double coset -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

namespace Line

variable {V W : Type} [Group V] [Group W] (L : Line V)

theorem same (x y : V) :
    (QuotientGroup.mk x : L.Points) = QuotientGroup.mk y ↔ ∃ k, x * L.incl k = y := by
  rw [QuotientGroup.eq]
  exact ⟨fun ⟨k,hk⟩ ↦ ⟨k,by rw [hk,mul_inv_cancel_left]⟩,
    fun ⟨k,hk⟩ ↦ ⟨k,by rw [← hk,inv_mul_cancel_left]⟩⟩

theorem sign_independent {x y g : V} {a b : L.K}
    (h : (QuotientGroup.mk x : L.Points) = QuotientGroup.mk y)
    (ha : x * L.incl a = g * x) (hb : y * L.incl b = g * y) : L.sign a = L.sign b := by
  obtain ⟨k,rfl⟩ := (L.same x y).mp h
  have e : k * b = a * k := L.inj (mul_left_cancel (a := x) (by
    rw [map_mul,map_mul,← mul_assoc,hb,← mul_assoc,← mul_assoc,ha]))
  have eq := congrArg L.sign e
  rw [map_mul,map_mul,mul_comm] at eq
  exact (mul_right_cancel₀ (IsUnit.ne_zero ((Group.isUnit k).map L.sign)) eq).symm

/-- The stabilizer and its sign in coordinates based at one double coset. -/
structure Chart (L : Line V) (M : Line W) where
  map : V →* W
  base : W
  lift : L.K → M.K
  square (k : L.K) : base * M.incl (lift k) = map (L.incl k) * base
  full (v : V) (k : M.K) : base * M.incl k = map v * base → v ∈ L.incl.range
  signs (k : L.K) : M.sign (lift k) = L.sign k

namespace Chart

variable {L : Line V} {M : Line W} (C : Chart L M)

def point (v : V) : M.Points := QuotientGroup.mk (C.map v * C.base)

theorem eq (u v : V) : C.point u = C.point v ↔
    (QuotientGroup.mk u : L.Points) = QuotientGroup.mk v := by
  rw [point,point,M.same,L.same]
  constructor
  · rintro ⟨k,hk⟩
    have h : C.base * M.incl k = C.map (u⁻¹ * v) * C.base := by
      rw [map_mul,map_inv,mul_assoc,← hk,mul_assoc,inv_mul_cancel_left]
    obtain ⟨a,ha⟩ := C.full _ _ h
    exact ⟨a,by rw [ha,mul_inv_cancel_left]⟩
  · rintro ⟨a,rfl⟩
    exact ⟨C.lift a,by rw [map_mul,mul_assoc,C.square,mul_assoc]⟩

def onPoints (x : L.Points) := C.point x.out

theorem apply_mk (u : V) : C.onPoints (QuotientGroup.mk u) = C.point u :=
  (C.eq _ _).mpr (Quotient.out_eq _)

theorem inj : Function.Injective C.onPoints := by
  intro x y h
  simpa only [Quotient.out_eq] using (C.eq x.out y.out).mp h

theorem equivariant (x : L.Points) (g : V) :
    C.onPoints (L.move g x) = M.move (C.map g) (C.onPoints x) := by
  induction x using QuotientGroup.induction_on with
  | _ w =>
    change C.onPoints (QuotientGroup.mk (g * w)) = _
    rw [C.apply_mk,C.apply_mk,point,map_mul,mul_assoc]
    rfl

theorem sign_eq {x : L.Points} {g : V} {a : L.K} {b : M.K}
    (ha : L.Returns x g a) (hb : M.Returns (C.onPoints x) (C.map g) b) :
    L.sign a = M.sign b := by
  rw [← C.signs]
  apply M.sign_independent (g := C.map g) (Quotient.out_eq (C.onPoints x)).symm _ hb
  rw [mul_assoc,C.square,← mul_assoc,← map_mul,show x.out * _ = _ from ha,map_mul,mul_assoc]

end Chart

end Line

end BMSZ.Counting.Cartans
