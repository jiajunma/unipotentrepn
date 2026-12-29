import CombUnipotent.Annihilator.OrbitDegree

/-! # The leading action of a whole two-sided basal span -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

namespace Standards
variable (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)
  [A : BMSZ.LocalAssumptions.RootAndCentre R]
  [C : BMSZ.LocalAssumptions.FiniteCharacters T]
  [H : BMSZ.LocalAssumptions.HighestCharacters Z]
  [N : BMSZ.LocalAssumptions.VermaNumbers Z]
  [Pr : BMSZ.LocalAssumptions.PrimitiveOrbit D]

  [Sl : BMSZ.LocalAssumptions.OrbitalSlices R]
  [PB : BMSZ.LocalAssumptions.OrdinaryBasis R]
  [Gr : BMSZ.LocalAssumptions.GradedTerms R]
  [Tw : BMSZ.LocalAssumptions.Twisting Z] [Rm : BMSZ.LocalAssumptions.RootImages R]

include Tw Rm Sl PB Gr Pr in
theorem order_le (u v : R.weyl) (h : Z.below P c lam u v) :
    Z.order P c lam u ≤ Z.order P c lam v := by
  rw [Z.order_orbit,Z.order_orbit]
  exact Nat.sub_le_sub_left (Z.half_mono P c lam u v h) _

include Tw Rm Sl PB Gr Pr in
theorem orbit_of_order (u v : R.weyl) (h : Z.below P c lam u v)
    (e : Z.order P c lam u = Z.order P c lam v) :
    Z.supportOrbit P c lam v = Z.supportOrbit P c lam u := by
  apply Z.orbit_of_half P c lam u v h
  have hu := Z.order_add_half P c lam u
  have hv := Z.order_add_half P c lam v
  rw [e] at hu
  exact Nat.add_left_cancel (hv.trans hu.symm)

include Tw Rm Sl PB Gr Pr in
theorem matrix_below (u v : R.weyl) (h : Z.below P c lam u v)
    (p : B.h → ℂ) (hp : p ∈ Powers.space ⊤ (Z.order P c lam u)) :
    Z.matrix P c lam (Z.irreducible P c lam v) p ∈ R.gamma (Z.supportOrbit P c lam u) := by
  rcases (Z.order_le P c lam u v h).eq_or_lt with e | lt
  · rw [← Z.orbit_of_order P c lam u v h e]
    rw [e] at hp
    exact Z.matrix_top P c lam v hp
  rw [Z.matrix_vanish P c lam v lt p hp]
  exact Submodule.zero_mem _

include Tw Rm Sl PB Gr Pr in
theorem double_top (u : R.weyl) (z : Coh (P.system c.χ lam))
    (hz : z ∈ Z.doubleSpan P c lam u) (p : B.h → ℂ)
    (hp : p ∈ Powers.space ⊤ (Z.order P c lam u)) :
    Z.matrix P c lam z p ∈ R.gamma (Z.supportOrbit P c lam u) := by
  unfold doubleSpan basal at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v,hv,rfl⟩ := hx
    exact Z.matrix_below P c lam u v hv p hp
  | zero => rw [map_zero,LinearMap.zero_apply]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add,LinearMap.add_apply]; exact Submodule.add_mem _ ha hb
  | smul a _ _ ha => rw [map_smul,LinearMap.smul_apply]; exact Submodule.smul_mem _ a ha

include Tw Rm Sl PB Gr Pr in
theorem double_lower (u : R.weyl) (z : Coh (P.system c.χ lam))
    (hz : z ∈ Z.doubleSpan P c lam u) {j : ℕ} (hj : j < Z.order P c lam u)
    (p : B.h → ℂ) (hp : p ∈ Powers.space ⊤ j) : Z.matrix P c lam z p = 0 := by
  unfold doubleSpan basal at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v,hv,rfl⟩ := hx
    exact Z.matrix_vanish P c lam v (hj.trans_le (Z.order_le P c lam u v hv)) p hp
  | zero => rw [map_zero,LinearMap.zero_apply]
  | add _ _ _ _ ha hb => rw [map_add,LinearMap.add_apply,ha,hb,zero_add]
  | smul a _ _ ha => rw [map_smul,LinearMap.smul_apply,ha,smul_zero]

end Standards
end BMSZ.Counting.Continuation.AV
