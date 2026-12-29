import CombUnipotent.Annihilator.Tally

/-!
# Reading the projective multiplicities on a single Verma column

The calculation works for a singular input. Each distinct specialization
weight is used once in the factorization of the matrix.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Module Wall RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
    {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

namespace Standards

variable (Z : Standards R Y) (P : Products T Y.obj) (c : Central R)
    (lam : B.Weight) {s : Finset Q.Q} {q : Q.Q}

def pointLabel (z : s) := Z.label (lam + z.val.val)

include c in
theorem point_injective [H : BMSZ.LocalAssumptions.HighestCharacters Z] :
    Function.Injective (Z.pointLabel lam (s := s)) := by
  intro x y e
  exact Subtype.ext (Subtype.ext (add_left_cancel ((H.classification c).1.1 e)))

theorem factor_label (link : Z.Linkage) (hc : CentreOrbits R) (he : Z.Classification c)
    (hs : Points lam q s) (z : s) (i : I) (hi : i ∈ Z.factors (lam+z.val.val)) :
    i ∈ Set.range (Z.pointLabel lam (s := s)) := by
  obtain ⟨ν,rfl⟩ := he.1.2 i
  have eq := (Z.factor c _ _ hi).unique (he.2 ν) (Y.simple _).1
  have hl := link _ _ hi
  let x : Q.Q := ⟨ν-lam,by
    have t := Q.Q.add_mem (Q.roots hl) z.val.prop
    rwa [show ν-(lam+z.val.val)+z.val.val = ν-lam by abel] at t⟩
  have hx : lam+x.val = ν := add_sub_cancel _ _
  refine ⟨⟨x,(hs x).mpr ?_⟩,show Z.label (lam+x.val) = Z.label ν by rw [hx]⟩
  rw [← Q.shift_iff lam c hc,hx]
  exact ((Q.shift_iff lam c hc q z.val).mpr ((hs _).mp z.prop)).trans eq

variable [A : BMSZ.LocalAssumptions.RootAndCentre R]
    [H : BMSZ.LocalAssumptions.HighestCharacters Z]
    [N : BMSZ.LocalAssumptions.VermaNumbers Z]

include c in
/-- All the constituents are indexed by the distinct points of the orbit. -/
theorem verma_points (hs : Points lam q s) (z : s) :
    Z.verma (lam+z.val.val) =
      ∑ y : s, ((Z.factors (lam+z.val.val)).count (Z.pointLabel lam y) : ℂ) •
        irrBasis I (Z.pointLabel lam y) := by
  have hi : Function.Injective (Z.pointLabel lam (s := s)) := Z.point_injective c lam
  have hx : Z.verma (lam+z.val.val) ∈ basal (irrBasis I) (Set.range (Z.pointLabel lam (s := s))) :=
    classOf_mem _ _ fun i h ↦ basic _ (Z.factor_label c lam N.linkage A.centre.2
      (H.classification c) hs z i h)
  simpa only [Basis.coord_apply,verma,classOf,counted] using
    sum_over_labels _ _ hi _ hx

omit A N H in
theorem top_read [E : BMSZ.LocalAssumptions.VermaTop Z] (η : B.Weight)
    (hr : R.RegularWeight η) (hd : R.DominantWeight η) (ξ : B.Weight) :
    (irrBasis I).coord (Z.label η) (Z.verma ξ) = if ξ = η then 1 else 0 := by
  rw [verma,classOf,Basis.coord_apply,counted,E.top η hr hd ξ]
  split <;> simp

omit A N in
theorem weight_entry [E : BMSZ.LocalAssumptions.VermaTop Z] (p z : Q.Q)
    (hr : R.RegularWeight (lam+p.val)) (hd : R.DominantWeight (lam+p.val)) (f : T.F) :
    (irrBasis I).coord (Z.label (lam+p.val)) (P.tensor f (Z.verma (lam+z.val))) =
      ((T.weights f).count (p-z) : ℂ) := by
  rw [H.tensor P f _,map_multiset_sum,Multiset.map_map,← sum_delta]
  congr 2
  funext v
  rw [Function.comp_apply,Z.top_read _ hr hd]
  have e : lam + z.val + v.val = lam + p.val ↔ v = p-z := by
    rw [add_assoc,add_right_inj,eq_sub_iff_add_eq,← Subtype.val_inj,AddSubgroup.coe_add,add_comm]
  simp only [e]

include c in
/-- The multiplicity matrix of projected tensors times the transpose
of the direct Verma matrix gives the tensor weight counts. -/
theorem tensor_column [E : BMSZ.LocalAssumptions.VermaTop Z] (hs : Points lam q s)
    (p : Q.Q) (hr : R.RegularWeight (lam+p.val)) (hd : R.DominantWeight (lam+p.val))
    (f : T.F) (z : s) :
    ((T.weights f).count (p-z.val) : ℂ) =
      ∑ y : s, (Z.multiplicity P (lam+p.val) f (lam+y.val.val) : ℂ) *
        ((Z.factors (lam+z.val.val)).count (Z.pointLabel lam y) : ℂ) := by
  rw [← Z.weight_entry P lam p z.val hr hd f,Z.verma_points c lam hs z]
  simp only [map_sum,map_smul,smul_eq_mul,P.tensor_irr,classOf,Basis.coord_apply,counted]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

end Standards
end BMSZ.Counting.Continuation.AV
