import CombUnipotent.Annihilator.HighestProofs

/-! # Restriction for every nested pair of admissible lattices -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}


attribute [local instance] Flag.Roots.centre_input Tensors.finite_input Standards.highest_input

theorem Flag.Roots.Lattice.shift_orbit (Q : R.Lattice) (lam : B.Weight)
    (c : Central R) (p q : Q.Q) :
    c.χ (lam+p.val) = c.χ (lam+q.val) ↔ ∃ w, (Q.action lam).act w p = q :=
  Q.shift_iff lam c R.centre_orbits p q

/-- The right group of the smaller lattice embeds in the larger one. -/
theorem Flag.Roots.Lattice.stabilizer_mono {Q Q' : R.Lattice} (lam : B.Weight)
    (h : Q'.Q ≤ Q.Q) : Q'.stabilizer lam ≤ Q.stabilizer lam :=
  fun _ hw ↦ h hw

theorem Flag.Roots.stabilizer_roots (R : B.Roots) (lam : B.Weight) :
    R.fullWeights.root.stabilizer lam = R.integralGroup lam :=
  R.fullWeights.root_stabilizer R.root_geometry lam

namespace Products
variable {M : I → Fibre D.U} (P : Products T M) (c : Central R) (lam : B.Weight)

/-- Orbit shifts and actual central projections at every parameter, with
no restriction on the simple labels beyond nonvanishing. -/
theorem shifts_unconditional [Fintype R.weyl] (live : ∀ i, Nontrivial (M i).V) :
    Nonempty (Shifts (chart (P.invariant c lam R.centre_orbits T.invariantCharacters))
      (Q.weights lam)) :=
  ⟨P.shifts c lam _ R.root_geometry R.centre_orbits T.finite_input.orbits live⟩

end Products

namespace Standards
variable (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)
  {Q' : R.Lattice} {T' : Tensors Q'} (P' : Products T' Y.obj) (h : Q'.Q ≤ Q.Q)

/-- Both continuation actions in Lemma 3.4, on the actual restriction isomorphism.
The common origin can be any point of the smaller coset. -/
theorem lemma_3_4_full (x : Coh (P.system c.χ lam)) :
    (∀ q, (Z.restriction P c lam P' h x).val q = x.val (AddSubgroup.inclusion h q)) ∧
    (∀ g, Z.restriction P c lam P' h ((Z.basis P c lam).action g x) =
      (Z.basis P' c lam).action g (Z.restriction P c lam P' h x)) ∧
    (∀ (g : Q.stabilizer lam) (g' : Q'.stabilizer lam), g.val = g'.val →
      Z.restriction P c lam P' h
        (RealTorus.Coherent.System.continuation (P.invariant c lam R.centre_orbits T.invariantCharacters) g x) =
      RealTorus.Coherent.System.continuation (P'.invariant c lam R.centre_orbits T'.invariantCharacters) g'
        (Z.restriction P c lam P' h x)) :=
  Z.lemma_3_4 P c lam P' h x

end Standards
end BMSZ.Counting.Continuation.AV
