import CombUnipotent.Annihilator.PrimitiveLabel

/-! # The orbit cutoff and the two coherent actions in Counting 3.28–3.30 -/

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

/-- Select exactly the indices whose polynomial label is supported on S. -/
def selected (S : Set (Dual ℂ D.L)) : Set R.weyl :=
  {u | ∃ O, Z.Corresponds P c lam u O ∧ O.variety ⊆ S}

include Tw Rm Sl PB Gr Pr Ht in
theorem mem_selected (S : Set (Dual ℂ D.L)) (u : R.weyl) :
    u ∈ Z.selected P c lam S ↔ Z.support P c lam u ⊆ S := by
  rw [Z.orbit_spec]
  constructor
  · rintro ⟨O,h,hs⟩
    rwa [← (Z.corresponds_iff P c lam u O).mp h]
  intro he
  exact ⟨_,(Z.corresponds_iff P c lam u _).mpr rfl,he⟩

include Tw Rm Sl PB Gr Pr Ht in
theorem lemma_3_28 (S : Set (Dual ℂ D.L)) (u : R.weyl)
    (O : D.Orbit) (h : Z.Corresponds P c lam u O) :
    Z.irreducible P c lam u ∈ Y.CohS S P c lam ↔ O.variety ⊆ S := by
  obtain ⟨q,hr,hd⟩ := Q.regular lam A.geometry
  rw [Z.cutoff P c lam u S q hr hd,(Z.corresponds_iff P c lam u O).mp h,← Z.orbit_spec]
  exact iff_of_eq (congrArg (fun X ↦ X ⊆ S) (Z.family_AV P c lam u q hr hd).symm)

include Tw Rm Sl PB Gr Pr Ht in
theorem lemma_3_29 [W : BMSZ.LocalAssumptions.WallNumbers Z Q]
    [Top : BMSZ.LocalAssumptions.VermaTop Z] [BG : BMSZ.LocalAssumptions.ProjectiveHigh Z P c]
    (u v : R.weyl) (h : Z.leftSpan P c lam v < Z.leftSpan P c lam u)
    (O T' : D.Orbit) (hu : Z.Corresponds P c lam u O) (hv : Z.Corresponds P c lam v T') :
    T'.variety ⊂ O.variety := by
  rw [(Z.corresponds_iff P c lam u O).mp hu,(Z.corresponds_iff P c lam v T').mp hv,
    ← Z.orbit_spec,← Z.orbit_spec]
  exact Z.strict_AV P c lam u v h

include Tw Rm Sl PB Gr Pr Ht in
theorem lemma_3_30 (S : Set (Dual ℂ D.L)) :
    Y.CohS S P c lam = basal (V := Coh (P.system c.χ lam))
      (Z.irreducible P c lam) (Z.selected P c lam S) ∧
    Preserves (E := Coh (P.system c.χ lam)) (Z.basis P c lam).action (Y.CohS S P c lam) ∧
    Preserves (E := Coh (P.system c.χ lam)) (RealTorus.Coherent.System.continuation
      (P.invariant c lam A.centre.2 T.invariantCharacters)) (Y.CohS S P c lam) := by
  obtain ⟨q,hr,hd⟩ := Q.regular lam A.geometry
  refine ⟨?_,Z.stable_left P c lam q hr hd S,Y.stable S P c lam _⟩
  rw [Z.cutoff_span P c lam S q hr hd]
  apply congrArg (basal (V := Coh (P.system c.χ lam)) (Z.irreducible P c lam))
  ext u
  rw [Z.mem_selected,support,Z.family_AV P c lam u q hr hd]
  rfl

end Standards
end BMSZ.Counting.Continuation.AV
