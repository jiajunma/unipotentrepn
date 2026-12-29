import CombUnipotent.Annihilator.LeastOccurrence
import CombUnipotent.Annihilator.Generate

/-!
# The orbital label of any first simple constituent

The right action uses the integral Weyl group and the generated
subrepresentation uses the full Weyl group, as in Counting (3.15).
Neither group is replaced by the stabilizer of the larger lattice.
-/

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
  [Ht : BMSZ.LocalAssumptions.OrbitalPolynomials R]

open Flag.Roots

include Tw Rm Sl PB Gr Pr Ht in
theorem in_gamma (u : R.weyl) {d : ℕ} {S : Submodule ℂ (B.h → ℂ)}
    (h : Z.FirstPart P c lam u d S) : S ≤ R.gamma (Z.supportOrbit P c lam u) := by
  obtain ⟨v,hv,p,hp,he⟩ := Z.rotated_witness P c lam u h.2.2.2
  have hw := (Ht.springer.1 (Z.supportOrbit P c lam u)).2.1
  have hi : Preserves (integralPolys R lam) (R.gamma (Z.supportOrbit P c lam u)) :=
    fun g ↦ hw g.val
  have hin := Z.rotate_mem P c lam v h.2.2.1.2.1 p hp
  refine Spread.containment h.2.2.1 hi _ hin ?_ he
  have hdeg := h.2.1 hp
  rw [Z.first_order P c lam u h] at hdeg
  exact hw v⁻¹ _ (Z.matrix_below P c lam u v hv p hdeg)

include Tw Rm Sl PB Gr Pr Ht in
theorem orbit_label (u : R.weyl) {d : ℕ} {S : Submodule ℂ (B.h → ℂ)}
    (h : Z.FirstPart P c lam u d S) :
    Spread.span R.onCartan S = R.gamma (Z.supportOrbit P c lam u) :=
  Spread.simple (Ht.springer.1 _) (Z.in_gamma P c lam u h) h.2.2.1.1

/-- The label test depends on the two actions and the geometry of
orbital polynomials. It contains no primitive ideal or support. -/
def Corresponds (u : R.weyl) (O : D.Orbit) : Prop :=
  ∃ d S, Z.FirstPart P c lam u d S ∧ Spread.span R.onCartan S = R.gamma O

include Tw Rm Sl PB Gr Pr Ht in
theorem corresponds_iff (u : R.weyl) (O : D.Orbit) :
    Z.Corresponds P c lam u O ↔ O = Z.supportOrbit P c lam u := by
  constructor
  · rintro ⟨d,S,h,hs⟩
    exact Ht.springer.2 (hs.symm.trans (Z.orbit_label P c lam u h))
  rintro rfl
  obtain ⟨S,h⟩ := Z.first_part P c lam u
  exact ⟨_,S,h,Z.orbit_label P c lam u h⟩

include Tw Rm Sl PB Gr Pr Ht in
theorem unique_orbit (u : R.weyl) : ∃! O, Z.Corresponds P c lam u O :=
  ⟨_,(Z.corresponds_iff P c lam u _).mpr rfl,
    fun O h ↦ (Z.corresponds_iff P c lam u O).mp h⟩

end Standards
end BMSZ.Counting.Continuation.AV
