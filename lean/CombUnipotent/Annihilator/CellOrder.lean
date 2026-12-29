import CombUnipotent.Annihilator.CellIdeal

/-! # Counting 3.19 on primitive ideals -/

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
  [W : BMSZ.LocalAssumptions.WallNumbers Z Q]
  [Top : BMSZ.LocalAssumptions.VermaTop Z]
  [Tw : BMSZ.LocalAssumptions.Twisting Z] [Rm : BMSZ.LocalAssumptions.RootImages R]
  [BG : BMSZ.LocalAssumptions.ProjectiveHigh Z P c]

variable [D₀ : BMSZ.LocalAssumptions.Duflo Z]
  (q : Q.Q) (hd : R.DominantWeight (lam+q.val))

/-- Use a label of the inverse cell to compute its generated left span. -/
def idealSpan (J : {J // PrimitiveAt (c.χ (lam+q.val)) J}) :
    Submodule ℂ (Coh (P.system c.χ lam)) :=
  Z.leftSpan P c lam (Z.cellLabel P c lam q (Z.idealCell P c lam q hd J))

omit N W Top Tw Rm BG D₀ in
theorem leftSpan_eq {u v : R.weyl} (h : v ∈ Z.leftCell P c lam u) :
    Z.leftSpan P c lam u = Z.leftSpan P c lam v := by
  apply le_antisymm
  · rw [leftSpan,leftSpan,span_reach]; exact h.2
  rw [leftSpan,leftSpan,span_reach]; exact h.1

theorem idealSpan_eq (J : {J // PrimitiveAt (c.χ (lam+q.val)) J}) (u : R.weyl)
    (h : u ∈ (Z.idealCell P c lam q hd J).val) :
    Z.idealSpan P c lam q hd J = Z.leftSpan P c lam u := by
  rw [(Z.label_spec P c lam q _).1] at h
  exact Z.leftSpan_eq P c lam h

theorem ideal_spec (J : {J // PrimitiveAt (c.χ (lam+q.val)) J}) :
    Z.wallIdeal lam q (Z.cellLabel P c lam q (Z.idealCell P c lam q hd J)) = J.val := by
  have he := congrArg Subtype.val (Z.idealCell_eq P c lam q hd J)
  rw [wallIdeal,ite_eq_left (Z.label_spec P c lam q _).2]
  exact he

/-- The correspondence (3.12) recovers the left cell of every
surviving label, in particular at each regular dominant weight. -/
theorem idealCell_of_label (u : R.weyl)
    (hu : Disjoint (R.descents lam u) (Q.wall lam q : Set _)) :
    (Z.idealCell P c lam q hd ⟨Z.ideal (lam+q.val) u,Z.primitive c A.centre.2 _ u⟩).val =
      Z.leftCell P c lam u := by
  let L : Z.liveCells P c lam q := ⟨Z.leftCell P c lam u,u,rfl,hu⟩
  have he : (⟨Z.ideal (lam+q.val) u,Z.primitive c A.centre.2 _ u⟩ :
      {J // PrimitiveAt (c.χ (lam+q.val)) J}) = Z.cellIdeal P c lam q L :=
    Subtype.ext (Z.cellIdeal_live P c lam q hd L u ⟨.refl,.refl⟩).symm
  rw [he,Z.cellIdeal_inverse]

/-- Counting Lemma 3.19. Both characters are the specified character,
which may be singular. No Goldie polynomial is used. -/
theorem lemma_3_19 (J K : {J // PrimitiveAt (c.χ (lam+q.val)) J}) :
    J.val ≤ K.val ↔ Z.idealSpan P c lam q hd K ≤ Z.idealSpan P c lam q hd J := by
  have he := Z.wall_order P c lam q hd
    (Z.cellLabel P c lam q (Z.idealCell P c lam q hd J))
    (Z.cellLabel P c lam q (Z.idealCell P c lam q hd K))
    (Z.label_spec P c lam q _).2
  rw [Z.ideal_spec,Z.ideal_spec] at he
  exact he


end Standards
end BMSZ.Counting.Continuation.AV
