import CombUnipotent.Cartans.RealParameterDoubleCell

/-! # The lattice translation in Counting §4.3 before (4.13) -/

noncomputable section

namespace BMSZ.Counting.Continuation.Wall
open BMSZ.Theory.Annihilator
open scoped Classical Pointwise

/-- H is the dual of the Cartan algebra, Y the set of irreducible Cartan
representations. The action of Q is tensoring by the corresponding characters. -/
structure Borel (Q A H Y K : Type) [AddCommGroup Q] [AddCommGroup A]
    [AddCommGroup H] [AddAction Q Y] where
  j : Q →+ A
  inj : Function.Injective j
  ξ : A ≃+ H
  d : Y → H
  character (β : Q) (y : Y) : d (β +ᵥ y) = ξ (j β) + d y
  w : K → A ≃+ A
  lattice : K → Q ≃+ Q
  square (k : K) (β : Q) : j (lattice k β) = w k (j β)
  base : A
  half : A

namespace Borel

variable {Q A H Y K : Type} [AddCommGroup Q] [AddCommGroup A]
  [AddCommGroup H] [AddAction Q Y] (D : Borel Q A H Y K)

def weight (k : K) (ν : Q) : H := D.ξ (D.w k (D.base + D.j ν) - D.half)

theorem difference (k : K) (ν β : Q) :
    D.weight k (ν + β) = D.ξ (D.j (D.lattice k β)) + D.weight k ν := by
  simp only [weight,D.square,map_add,map_sub]
  abel

/-- Any translation rule compatible with the differential has to use wβ. -/
theorem forced {k : K} {Γ : Q → Y} (hd : ∀ ν, D.d (Γ ν) = D.weight k ν)
    {ν β γ : Q} (he : Γ (ν + β) = γ +ᵥ Γ ν) : γ = D.lattice k β := by
  have h := hd (ν + β)
  rw [he,D.character,hd,D.difference] at h
  exact D.inj (D.ξ.injective (add_right_cancel h))

theorem printed {k : K} {Γ : Q → Y} (hd : ∀ ν, D.d (Γ ν) = D.weight k ν)
    (he : ∀ ν β, Γ (ν + β) = β +ᵥ Γ ν) (β : Q) : D.w k (D.j β) = D.j β := by
  rw [← D.square,← D.forced hd (he 0 β)]

structure Rules (k : K) (Γ : Q → Y) : Prop where
  shift (ν β : Q) : Γ (ν + β) = D.lattice k β +ᵥ Γ ν
  weight (ν : Q) : D.d (Γ ν) = D.weight k ν

def extend (k : K) (y : Y) (ν : Q) : Y := D.lattice k ν +ᵥ y

theorem extend_zero (k : K) (y : Y) : D.extend k y 0 = y := by simp [extend]

theorem extend_rules (k : K) {y : Y} (hy : D.d y = D.weight k 0) :
    D.Rules k (D.extend k y) := by
  constructor
  · intro ν β
    rw [extend,extend,map_add,add_comm,add_vadd]
  · intro ν
    rw [extend,D.character,hy,← D.difference,zero_add]

theorem determines {k : K} {Γ : Q → Y} (h : D.Rules k Γ) : Γ = D.extend k (Γ 0) := by
  funext ν
  simpa only [extend,zero_add] using h.shift 0 ν

def seeds (k : K) : {Γ : Q → Y // D.Rules k Γ} ≃ {y : Y // D.d y = D.weight k 0} where
  toFun Γ := ⟨Γ.val 0,Γ.property.weight 0⟩
  invFun y := ⟨D.extend k y.val,D.extend_rules k y.property⟩
  left_inv Γ := Subtype.ext (D.determines Γ.property).symm
  right_inv y := Subtype.ext (D.extend_zero k y.val)

end Borel

end BMSZ.Counting.Continuation.Wall
