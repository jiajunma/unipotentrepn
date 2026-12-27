import CombUnipotent.Cartans.FamilySpLines

/-! # Symplectic orbit representatives for the literal source rows -/

noncomputable section

namespace BMSZ.Counting.CartanSp
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB Cartans Orbit Symbols Continuation
open scoped Classical

variable {xs : DualPart} {w : Signs} {H : Type} [Group H]

namespace Symplectic
variable (h : DualOrbit xs (root .C)) (i : Branch) (D : H ≃* integralPair xs .C)
  (e : ∀ x : Forms (AxisB xs .C) (AxisG xs .C), AxisB xs .C ⊕ AxisG xs .C ≃ x.coords)

theorem empty (k : SourceIndex .C w) (hb : (badSource .C k.1).rank ≠ rankB xs .C) :
    modelRow h i w k = none :=
  empty_bad (c := Bpart xs .C) (d := Gpart xs .C) (S := badSource .C k.1)
    (T := datum .C k.2.val) (inducing_inj _ _ k.1) (inducing_inj _ _ k.2.val) hb

theorem alignment (a : All false e) :
    Aligned D ((orbitTable false D e).row a) (modelRow h i (signature xs .C) (rowC (read a))) := by
  rw [← rep_entry]
  let z := (rep a).entry
  have hb := ((badC_rank z.u z.l).trans z.bad).symm
  have hg := ((goodC_rank z.t z.k z.c z.d).trans z.good).symm
  let f : AxisB xs .C ≃ CBad z.u z.l := Fintype.equivOfCardEq hb
  let g : AxisG xs .C ≃ CGood z.t z.k z.c z.d := Fintype.equivOfCardEq hg
  refine aligned_pair (c := Bpart xs .C) (d := Gpart xs .C) (S := BadC z.u z.l)
    (T := GoodC z.t z.k z.c z.d) ((orbitTable false D e).row a) D
    (hi := inducing_inj .absent (.across true) (z.u,(),z.l))
    (hj := inducing_inj (.across true) (.same false) (z.t,z.k,(z.c,z.d)))
    hb hg (Frame.transport f g) (fun _ ↦ rfl) ?_
  exact compare_lines (rep a) _ (orderedC z.t z.u z.c z.d z.l z.k) f g rfl rfl rfl rfl rfl

def family : Family D (orbitTable false D e).row (modelRow h i (signature xs .C)) :=
  Family.active ((crossOrbits false e).trans (indicesC _ _))
    (alignment h i D e) (empty h i)

theorem parameters (hw : Form xs .C w) : (orbitTable false D e).Parameters D h i w := by
  obtain ⟨hf,he⟩ := balanced h hw (Or.inl rfl)
  rw [OrbitTable.Parameters,ite_eq_left hf,he]
  let F := family h i D e
  exact ⟨F.place,F.matching⟩

theorem representatives (hw : Form xs .C w) :
    (orbitTable false D e).Representatives D h i w :=
  (parameters h i D e hw).representatives

end Symplectic

namespace Genuine
variable (h : DualOrbit xs (root .M)) (i : Branch) (D : H ≃* integralPair xs .M)
  (e : ∀ x : Forms (AxisB xs .M) (AxisG xs .M), AxisB xs .M ⊕ AxisG xs .M ≃ x.coords)

theorem empty (k : SourceIndex .M w) (hb : (badSource .M k.1).rank ≠ rankB xs .M) :
    modelRow h i w k = none :=
  empty_bad (c := Bpart xs .M) (d := Gpart xs .M) (S := badSource .M k.1)
    (T := datum .M k.2.val) (inducing_inj _ _ k.1) (inducing_inj _ _ k.2.val) hb

theorem alignment (a : All true e) :
    Aligned D ((orbitTable true D e).row a) (modelRow h i (signature xs .M) (rowM (read a))) := by
  rw [← rep_entry]
  let z := (rep a).entry
  have hb := ((badM_rank z.t z.c z.d).trans z.bad).symm
  have hg := ((goodM_rank z.u z.k z.l).trans z.good).symm
  let f : AxisB xs .M ≃ MBad z.t z.c z.d := Fintype.equivOfCardEq hb
  let g : AxisG xs .M ≃ MGood z.u z.k z.l := Fintype.equivOfCardEq hg
  refine aligned_pair (c := Bpart xs .M) (d := Gpart xs .M) (S := BadM z.t z.c z.d)
    (T := GoodM z.u z.k z.l) ((orbitTable true D e).row a) D
    (hi := inducing_inj .absent (.same false) (z.t,(),(z.c,z.d)))
    (hj := inducing_inj (.across false) (.across false) (z.u,z.k,z.l))
    hb hg (Frame.transport f g) (fun _ ↦ rfl) ?_
  exact compare_lines (rep a) _ (orderedM z.t z.u z.c z.d z.l z.k) f g rfl rfl rfl rfl rfl

def family : Family D (orbitTable true D e).row (modelRow h i (signature xs .M)) :=
  Family.active ((crossOrbits true e).trans (indicesM _ _))
    (alignment h i D e) (empty h i)

theorem parameters (hw : Form xs .M w) : (orbitTable true D e).Parameters D h i w := by
  obtain ⟨hf,he⟩ := balanced h hw (Or.inr rfl)
  rw [OrbitTable.Parameters,ite_eq_left hf,he]
  let F := family h i D e
  exact ⟨F.place,F.matching⟩

theorem representatives (hw : Form xs .M w) :
    (orbitTable true D e).Representatives D h i w :=
  (parameters h i D e hw).representatives

end Genuine

end BMSZ.Counting.CartanSp
