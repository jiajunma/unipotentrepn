import CombUnipotent.Annihilator.OrbitTerm
import CombUnipotent.Annihilator.FamilyOrbit
import CombUnipotent.Annihilator.SimpleNumerator
import CombUnipotent.Annihilator.Values

/-! # The order of (3.10) and the annihilator variety -/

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

/-- Codimension in the negative root coordinates of any orbital closure for the family. -/
def codimension (u : R.weyl) : ℕ := R.degreeOf (Z.supportOrbit P c lam u)

theorem orbital_sample (u : R.weyl) (q : Q.Q) (hr : R.RegularWeight (lam+q.val))
    (hd : R.DominantWeight (lam+q.val)) :
    (∀ j < Z.codimension P c lam u, Z.numerator P c lam u j (lam+q.val) = 0) ∧
    Z.numerator P c lam u (Z.codimension P c lam u) (lam+q.val) ≠ 0 ∧
    Z.numerator P c lam u (Z.codimension P c lam u) (lam+q.val) ∈
      R.gamma (Z.supportOrbit P c lam u) := by
  have e := R.simple_term R.root_geometry (Z.quotient (u.val (lam+q.val)))
    (Z.supportOrbit P c lam u) (Z.regular_support P c lam q hr hd u)
  refine ⟨fun j hj ↦ ?_,?_⟩
  · rw [← Z.moment_simple P c lam u q hr hd j]
    exact e.1 j hj
  rw [← Z.moment_simple P c lam u q hr hd]
  exact e.2

/-- The order is determined by the orbit of the annihilator of the simple
module. There is no factorization or multiplicity-one hypothesis here. -/
theorem order_orbit (u : R.weyl) :
    Z.order P c lam u = R.positive.card - (Z.supportOrbit P c lam u).half := by
  obtain ⟨q,hr,hd⟩ := Q.regular lam R.root_geometry
  exact Z.recover_order P c lam u (Z.codimension P c lam u)
    (fun j hj p hp hp' ↦ (Z.orbital_sample P c lam u p hp hp').1 j hj)
    ⟨_,(Z.orbital_sample P c lam u q hr hd).2.1⟩

theorem order_add_half (u : R.weyl) :
    Z.order P c lam u + (Z.supportOrbit P c lam u).half = R.positive.card := by
  rw [Z.order_orbit,Nat.sub_add_cancel (Sl.slices _).2.1]

theorem matrix_top (u : R.weyl) :
    Powers.space ⊤ (Z.order P c lam u) ≤
      (R.gamma (Z.supportOrbit P c lam u)).comap
        (Z.matrix P c lam (Z.irreducible P c lam u)) := by
  rw [Z.order_orbit]
  exact Z.recover_matrix P c lam u (Z.codimension P c lam u) _
    (fun j hj q hr hd ↦ (Z.orbital_sample P c lam u q hr hd).1 j hj)
    (fun q hr hd ↦ (Z.orbital_sample P c lam u q hr hd).2.2)

omit Sl PB Gr Pr in
theorem matrix_vanish (u : R.weyl) {j : ℕ} (hj : j < Z.order P c lam u)
    (p : B.h → ℂ) (hp : p ∈ Powers.space ⊤ j) :
    Z.matrix P c lam (Z.irreducible P c lam u) p = 0 := by
  have h := (Z.first P c lam u).1
  have hz := Z.recover_matrix P c lam u j ⊥
    (fun k hk q _ _ ↦ h k (hk.trans hj) _) (fun q _ _ ↦ (Submodule.mem_bot (R := ℂ)).mpr (h j hj _))
  have he : Z.matrix P c lam (Z.irreducible P c lam u) p ∈ (⊥ : Submodule ℂ (B.h → ℂ)) := hz hp
  rwa [Submodule.mem_bot] at he

end Standards
end BMSZ.Counting.Continuation.AV
