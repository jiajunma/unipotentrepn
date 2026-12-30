import CombUnipotent.Annihilator.DescentMoment
import CombUnipotent.Annihilator.DescentLeast
import CombUnipotent.Annihilator.FirstDegree

/-! # Existence of the leading degree without a block comparison
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
    {T : Tensors Q} {I : Type} {Y : HighestLabels B I}
    (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)

attribute [local instance] Flag.Roots.centre_input Standards.highest_input

theorem first_degree_full (w : R.weyl) :
    ∃ d < Nat.card R.weyl, Z.FirstDegree P c lam w d := by
  obtain ⟨q,hq,_⟩ := Q.regular lam R.root_geometry
  let ν := lam+q.val
  let := R.finite_weyl
  let : Fintype R.weyl := Fintype.ofFinite _
  obtain ⟨x,hx⟩ := separate_forms (fun v : R.weyl ↦ v.val ν) (R.root_geometry.free ν hq)
  let z := Z.irreducible P c lam w
  let b := (Z.basis P c lam).b
  rw [Nat.card_eq_fintype_card]
  by_contra! hf
  have ha := vandermonde (fun v : R.weyl ↦ v.val ν x) (fun v ↦ b.repr z v) hx (by
    intro i hi
    have h0 : Z.numerator P c lam w i ν = 0 := by
      by_contra ne
      obtain ⟨d,hd,hd'⟩ := Z.least_moment P c lam w i ν ne
      exact hf d (hd.trans_lt hi) hd'
    exact (Z.coherent_moment P c lam z i ν x).symm.trans (congrFun h0 x))
  apply (Z.irreducible P c lam).ne_zero w
  exact b.repr.injective (by ext v; rw [map_zero]; exact ha v)

end BMSZ.Counting.Continuation.AV.Standards
