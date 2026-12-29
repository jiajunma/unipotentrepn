import CombUnipotent.Annihilator.EffectiveTranslation

/-! # Identification of the regular lifts without a translation assumption -/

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

theorem same_of_isolating (iso : T.Isolating c) (p q : Q.Q)
    (hr : R.RegularWeight (lam+p.val)) (hd : R.DominantWeight (lam+p.val))
    (hr' : R.RegularWeight (lam+q.val)) (hd' : R.DominantWeight (lam+q.val)) :
    (Z.atRegular P c lam p hr).val = (Z.atRegular P c lam q hr').val := by
  have := R.root_geometry.finite
  obtain ⟨r,ht⟩ := H.triangular _ hr'
  refine Genuine.same_basis _ _ (Z.positive_translation P c lam iso p q hr hd hr' hd')
    (Z.positive_translation P c lam iso q p hr' hd' hr hd) (Z.basis P c lam).b ?_ r ?_
  · intro i
    rw [Z.atRegular_coord,Z.read_verma,Nat.cast_ne_zero,← Nat.pos_iff_ne_zero,mult,
      List.count_pos_iff]
    obtain ⟨_,h⟩ := H.triangular _ hr
    obtain ⟨l,hl,_⟩ := h i
    exact hl.mem_iff.mpr (List.mem_cons_self ..)
  intro i j h
  rw [Z.atRegular_coord,Z.read_verma,Nat.cast_ne_zero,← Nat.pos_iff_ne_zero,mult,
    List.count_pos_iff] at h
  obtain ⟨l,hl,ht'⟩ := ht i
  have hinj : Function.Injective (fun u : R.weyl ↦ Z.label (u.val (lam+q.val))) :=
    (Z.orbit c R.root_geometry (H.classification c) _ hr').injective
  rcases List.mem_cons.mp (hl.mem_iff.mp h) with e|e
  · exact Or.inl (hinj e.symm)
  obtain ⟨k,hk,he⟩ := ht' _ e
  exact Or.inr ((hinj he) ▸ hk)

include P H A C in
theorem mult_of_isolating (iso : T.Isolating c) (p q : Q.Q)
    (hr : R.RegularWeight (lam+p.val)) (hd : R.DominantWeight (lam+p.val))
    (hr' : R.RegularWeight (lam+q.val)) (hd' : R.DominantWeight (lam+q.val))
    (u v : R.weyl) : Z.mult (lam+p.val) u v = Z.mult (lam+q.val) u v := by
  apply Nat.cast_injective (R := ℂ)
  rw [← Z.read_verma P c lam p u v,← Z.read_verma P c lam q u v,
    ← Z.atRegular_coord P c lam p hr,← Z.atRegular_coord P c lam q hr',
    Z.same_of_isolating P c lam iso p q hr hd hr' hd']

/-- The regular evaluation formula with the original choice of simple basis. -/
theorem eq_3_5_of_isolating (iso : T.Isolating c) (u : R.weyl) (q : Q.Q)
    (hr : R.RegularWeight (lam+q.val)) (hd : R.DominantWeight (lam+q.val)) :
    (Z.irreducible P c lam u).val q = Z.simple (u.val (lam+q.val)) := by
  let t := Q.regular lam R.root_geometry
  rw [irreducible,Z.same_of_isolating P c lam iso _ q t.choose_spec.1 t.choose_spec.2 hr hd]
  exact (Z.atRegular P c lam q hr).prop u

end Standards
end BMSZ.Counting.Continuation.AV
