import CombUnipotent.Annihilator.DescentColumns
import CombUnipotent.Annihilator.DescentRight
import CombUnipotent.Annihilator.DescentPaired

/-! # Counting 3.13(ii) and (iii) on the coherent simple basis
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
    {T : Tensors Q} {I : Type} {Y : HighestLabels B I}
    (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)

attribute [local instance] Flag.Roots.centre_input Standards.highest_input

/-- Jantzen's equivalence on the entire Weyl label set. No point on
the chosen wall in the original lattice coset is required. -/
theorem lemma_3_13_ii_iii (a : R.positive) (ha : R.simpleIntegral lam a)
    (s : R.integralGroup lam) (hs : s.val = R.reflection a) (w : R.weyl) :
    rightAction P c lam s (Z.irreducible P c lam w) = -Z.irreducible P c lam w ↔
      w.val a.val ∈ R.positive := by
  let := R.finite_weyl
  refine Jantzen.paired_criterion (k := ℂ) (V := Coh (P.system c.χ lam)) (ι := R.weyl)
    (Z.basis P c lam).b (fun v ↦ v * R.reflection a)
    {v | v.val a.val ∈ R.positive} (Z.irreducible P c lam) (rightAction P c lam s)
    (Z.right_reflection P c lam a s hs) (R.paired_labels a)
    (fun v hv ↦ R.opposite_label a v hv) ?_ w
  intro v hv i
  exact Z.paired_columns P c lam a ha v hv i

/-- Simple generators negating the coherent basis element. The generator
must come from the simple roots of this integral subsystem. -/
def coherentDescents (w : R.weyl) : Set (R.integralGroup lam) :=
  {s | (∃ a, R.simpleIntegral lam a ∧ s.val = R.reflection a) ∧
    rightAction P c lam s (Z.irreducible P c lam w) = -Z.irreducible P c lam w}

theorem coherent_descents (w : R.weyl) :
    Z.coherentDescents P c lam w = R.descents lam w := by
  ext s
  constructor
  · rintro ⟨⟨a,ha,hs⟩,he⟩
    exact ⟨a,ha,hs,(Z.lemma_3_13_ii_iii P c lam a ha s hs w).mp he⟩
  rintro ⟨a,ha,hs,hp⟩
  exact ⟨⟨a,ha,hs⟩,(Z.lemma_3_13_ii_iii P c lam a ha s hs w).mpr hp⟩

end BMSZ.Counting.Continuation.AV.Standards
