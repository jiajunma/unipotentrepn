import CombUnipotent.Annihilator.RankComparison
import CombUnipotent.Annihilator.Extremal
import CombUnipotent.Annihilator.SimpleFamily

/-! # Positivity of translations by extremal tensors -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}


namespace Products
variable {M : I → Fibre D.U} (P : Products T M)

/-- An isolated translation preserves actual classes, also on a wall.
The simple labels may belong to either the complex or the real category. -/
theorem positive_value (c : Central R) (lam : B.Weight)
    (iso : T.Isolating c) (live : ∀ j, Nontrivial (M j).V) (p q : Q.Q)
    (hr : R.RegularWeight (lam+p.val)) (hd : R.DominantWeight (lam+p.val))
    (hd' : R.DominantWeight (lam+q.val)) (x : Coh (P.system c.χ lam))
    (hx : Genuine (irrBasis I) (x.val p)) : Genuine (irrBasis I) (x.val q) := by
  obtain ⟨f,hf⟩ := iso lam p q hr hd hd'
  rw [← hf.value P live x]
  have ht : Genuine (irrBasis I) (P.tensor f (x.val p)) := by
    refine Genuine.preserves (P.tensor f) ?_ hx
    intro i
    rw [tensor_irr]
    exact ⟨_,rfl⟩
  refine Genuine.preserves _ ?_ ht
  intro i
  rw [project_apply]
  split
  · exact Genuine.single _
  exact Genuine.zero

end Products

namespace Standards
variable (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)
  [A : BMSZ.LocalAssumptions.RootAndCentre R]
  [C : BMSZ.LocalAssumptions.FiniteCharacters T]
  [H : BMSZ.LocalAssumptions.HighestCharacters Z]

/-- The cone of genuine classes at a dominant regular evaluation does not
depend on the point. Here we prove one inclusion. -/
theorem positive_translation (iso : T.Isolating c) (p q : Q.Q)
    (hr : R.RegularWeight (lam+p.val)) (hd : R.DominantWeight (lam+p.val))
    (hr' : R.RegularWeight (lam+q.val)) (hd' : R.DominantWeight (lam+q.val))
    (u : R.weyl) :
    Genuine (Z.atRegular P c lam q hr').val ((Z.atRegular P c lam p hr).val u) := by
  let ev : Coh (P.system c.χ lam) →ₗ[ℂ] KGroup I :=
    (chart (P.invariant c lam A.centre.2 T.invariantCharacters)).value q
  have hb := Z.regular_evaluation P c lam A.centre.2 T.invariantCharacters (H.tensor P)
    R.root_geometry (H.classification c) H.triangular C.orbits q hr'
  have hi : Function.Injective ev := Chart.injective _ hb.1
  refine (Genuine.iff_of_hit (V := Coh (P.system c.χ lam)) (W := KGroup I)
    (Z.atRegular P c lam q hr').val (irrBasis I) ev hi (fun v ↦ Z.label (v.val (lam+q.val)))
    (Z.atRegular P c lam q hr').prop _).mp ?_
  refine P.positive_value c lam iso (fun i ↦ (Y.simple i).1) p q hr hd hd'
    ((Z.atRegular P c lam p hr).val u) ?_
  rw [(Z.atRegular P c lam p hr).prop]
  exact Genuine.single _

end Standards
end BMSZ.Counting.Continuation.AV
