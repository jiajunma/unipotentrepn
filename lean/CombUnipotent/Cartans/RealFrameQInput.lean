import CombUnipotent.Cartans.RealFrameQTable

/-! # From the original quaternionic space and its signature to the finite table -/

noncomputable section

namespace BMSZ.Counting.CartanQ.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Orbit Cartans
open CartanSp (AxisG rankB rankG)
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {p q : ℕ} {xs : DualPart} {W : Type} [Group W]

variable {s : Analysis.Kind} {z : Signs} (h : DualOrbit xs (root s))
  (i : Branch) (D : W ≃* integralPair xs s) (hz : Form xs s z)

structure Input (C : ClassicalSpace V) (s : Analysis.Kind) (z : Signs) : Prop where
  kind : s = .Cstar ∨ s = .Dstar
  he : C.ε = if s = .Cstar then -1 else 1
  hj : C.ε * C.d = -1
  hs : C.gradingSignature = z

omit [FiniteDimensional ℂ V] in
theorem Input.sympl (d : Input C .Cstar (p,q)) : InC C p q := by
  have he : C.ε = -1 := d.he
  have hj := d.hj
  rw [he,neg_one_mul,neg_inj] at hj
  exact ⟨he,hj,d.hs⟩

omit [FiniteDimensional ℂ V] in
theorem Input.orth (d : Input C .Dstar (p,q)) (h : DualOrbit xs (root .Dstar))
    (hz : Form xs .Dstar (p,q)) :
    InD C (2*half h + Fintype.card (AxisG xs .Dstar)) := by
  have he : C.ε = 1 := d.he
  have hj := d.hj
  rw [he,one_mul] at hj
  have ht := CartanD.total h hz rfl
  have hp : p = q := hz.allowed
  refine ⟨he,hj,d.hs.trans ?_⟩
  rw [twice_half h (Or.inr rfl)]
  change (p,q) = (rankB xs .Dstar + rankG xs .Dstar,rankB xs .Dstar + rankG xs .Dstar)
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

variable (d : Input C s z)

def givenTable : OrbitTable W := by
  obtain ⟨p,q⟩ := z
  cases s <;> try solve | have hk := d.kind; simp at hk
  · exact CShape.subgroupTable h i D d.sympl
  · exact DShape.subgroupTable h i D (d.orth h hz)

theorem given_eq : givenTable h i D hz d = finiteTable h i D hz := by
  obtain ⟨p,q⟩ := z
  rcases d.kind with rfl|rfl
  · exact CShape.subgroup_eq h i D d.sympl
  · exact DShape.subgroup_eq h i D (d.orth h hz)

end BMSZ.Counting.CartanQ.Langlands
