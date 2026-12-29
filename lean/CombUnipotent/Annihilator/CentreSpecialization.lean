import CombUnipotent.Annihilator.CentreOrbit
import CombUnipotent.Annihilator.SingularAV

/-! # Surjectivity onto the support cutoff at every infinitesimal character -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}


namespace HighestLabels
/-- The stabilizer average can be taken inside the specified support.
Adapted from the Kimi translation by removing the obsolete
finite-character instance. -/
theorem controlled_value {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
    {T : Tensors Q} {I : Type} (Y : HighestLabels B I) (P : Products T Y.obj)
    (c : Central R) (lam : B.Weight) (q : Q.Q)
    (z : Coh (P.system c.χ lam)) (S : Set (Dual ℂ D.L)) :
  classAV Y.obj (z.val q) ⊆ S ↔ ∃ x ∈ Y.CohS S P c lam, x.val q = z.val q :=
  by
    letI : BMSZ.LocalAssumptions.RootAndCentre R := R.centre_input
    constructor
    · exact Y.lift_AV P c lam q z S
    · rintro ⟨x, hx, he⟩
      rw [← he, classAV_subset, ← Y.KS_eq S]
      exact (Y.mem_CohS S P c lam x).mp hx q

end HighestLabels

namespace Standards
variable (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)

include Z in
theorem surjective_full (q : Q.Q) : Function.Surjective ((P.system c.χ lam).evaluation q) := by
  intro v
  let f : Coh (P.system c.χ lam) →ₗ[ℂ] KGroup I :=
    (chart (P.invariant c lam R.centre_orbits T.invariantCharacters)).value q
  have hx : v.val ∈ Products.block Y.obj (c.χ (lam+q.val)) := v.prop
  rw [Z.block_full c] at hx
  have ht := Z.orbit_span (lam+q.val) f.range
    (fun w ↦ ⟨Z.family P c lam R.centre_orbits T.invariantCharacters (Z.tensor_identity P) w,rfl⟩) hx
  obtain ⟨z,hz⟩ := ht
  exact ⟨z,Subtype.ext hz⟩

include Z in
theorem controlled_specialization (q : Q.Q) (v : (P.system c.χ lam).block q)
    (S : Set (Dual ℂ D.L)) :
    classAV Y.obj v.val ⊆ S ↔ ∃ x ∈ Y.CohS S P c lam, x.val q = v.val := by
  obtain ⟨z,rfl⟩ := Z.surjective_full P c lam q v
  exact Y.controlled_value P c lam q z S

end Standards
end BMSZ.Counting.Continuation.AV
