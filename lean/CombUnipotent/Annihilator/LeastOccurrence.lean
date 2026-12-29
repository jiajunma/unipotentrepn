import CombUnipotent.Annihilator.DoubleDegree
import CombUnipotent.Annihilator.DetectOrder
import CombUnipotent.Annihilator.PairingMinimal

/-! # The first symmetric degree detected by the integral right action -/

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

open Flag.Roots

/-- Occurrence at the first degree of a two-sided basal span. The
definition uses no orbit, numerical order or geometric comparison. -/
def FirstPart (u : R.weyl) (d : ℕ) (S : Submodule ℂ (B.h → ℂ)) : Prop :=
  IsLeast {j | Z.detected P c lam u j} d ∧
    S ≤ Powers.space ⊤ d ∧ SimpleSpace (integralPolys R lam) S ∧ Z.occursIn P c lam u S

include Tw Rm Sl PB Gr Pr in
theorem least_degree (u : R.weyl) :
    IsLeast {j | Z.detected P c lam u j} (Z.order P c lam u) := by
  refine ⟨Z.detects_order P c lam u,?_⟩
  intro j hj
  obtain ⟨v,hv,p,hp,he⟩ := Z.rotated_witness P c lam u
    (S := Powers.space ⊤ j) hj
  by_contra! ht
  apply he
  rw [rotate,Z.matrix_vanish P c lam v (ht.trans_le (Z.order_le P c lam u v hv)) p hp,map_zero]

include Tw Rm Sl PB Gr Pr in
theorem first_part (u : R.weyl) :
    ∃ S, Z.FirstPart P c lam u (Z.order P c lam u) S := by
  have := A.geometry.finite
  have := Powers.finite (E := B.h) ⊤ (Z.order P c lam u)
  have h := Z.detects_order P c lam u
  unfold detected occursIn at h
  obtain ⟨S,hle,hs,he⟩ := h.simple (fun g ↦ R.on_homogeneous g.val _)
  exact ⟨S,Z.least_degree P c lam u,hle,hs,he⟩

include Tw Rm Sl PB Gr Pr in
theorem first_order (u : R.weyl) {d : ℕ} {S : Submodule ℂ (B.h → ℂ)}
    (h : Z.FirstPart P c lam u d S) : d = Z.order P c lam u :=
  h.1.unique (Z.least_degree P c lam u)

omit Tw Rm Sl PB Gr Pr N in
theorem no_lower (u : R.weyl) {d : ℕ} {S : Submodule ℂ (B.h → ℂ)}
    (h : Z.FirstPart P c lam u d S) (j : ℕ) (hj : j < d) :
    ¬ Z.detected P c lam u j := fun he ↦ hj.not_ge (h.1.2 he)

end Standards
end BMSZ.Counting.Continuation.AV
