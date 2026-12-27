import CombUnipotent.Theory.GenuineCartanData

/-! # The Cartan inclusion in the ambient cover and the actual normalizer action -/

noncomputable section

namespace BMSZ.Theory.GenuineCartan
open Counting Counting.BlockSigns
open SplitVogan (Torus Character pull)
open scoped Classical

open ClassicalSpace (symplectic)
variable {n : ℕ} {G : Type} [Group G] {K : Subgroup G} {g : SignedPerm (Fin n)}

variable {P : Subgroup G}

namespace Data
variable (D : Data K P n)

def lift : group n →* P where
  toFun t := (D.exists_lift t).choose
  map_one' := by
    apply D.unique
    · exact (D.exists_lift 1).choose_spec.1.trans (by rw [map_one,map_one]; exact (map_one _).symm)
    exact (D.exists_lift 1).choose_spec.2.trans ((map_one _).trans (map_one _).symm)
  map_mul' s t := by
    apply D.unique
    · refine (D.exists_lift (s*t)).choose_spec.1.trans ?_
      rw [map_mul,map_mul,Subgroup.coe_mul,map_mul,(D.exists_lift s).choose_spec.1,
        (D.exists_lift t).choose_spec.1]
    refine (D.exists_lift (s*t)).choose_spec.2.trans ?_
    rw [map_mul,map_mul,(D.exists_lift s).choose_spec.2,(D.exists_lift t).choose_spec.2]

theorem matrix_lift (t : group n) : D.matrix (D.lift t) = axis n (torus n t) :=
  (D.exists_lift t).choose_spec.1

theorem root_lift (t : group n) : D.root (D.lift t) = phase n t :=
  (D.exists_lift t).choose_spec.2

def presentation : Presentation K n where
  matrix := D.matrix
  onto := D.onto
  maximal := D.maximal
  includeH := P.subtype.comp D.lift
  projects := D.matrix_lift
  injective := by
    intro a b he
    have he' : D.lift a = D.lift b := Subtype.ext he
    apply ext
    · apply injective_axis
      rw [← D.matrix_lift,← D.matrix_lift,he']
    rw [← D.root_lift,← D.root_lift,he']
  preimage v a hv := by
    let x : P := ⟨v,D.diagonal _ _ hv⟩
    let t : group n := ⟨(a,D.root.toHomUnits x),(mem _ _).mpr (D.signs x a hv)⟩
    have he : D.lift t = x :=
      D.unique _ _ ((D.matrix_lift t).trans hv.symm) (D.root_lift t)
    exact ⟨t,congrArg (fun x : P ↦ x.val) he⟩
  line := D.line
  compatible t ht := by
    let k : K := ⟨(D.lift t).val,D.maximal _ (by rw [D.matrix_lift]; exact compact_sign _ ht)⟩
    exact ⟨k,rfl,(D.agree (D.lift t) k rfl).symm.trans (D.root_lift t)⟩

end Data

end BMSZ.Theory.GenuineCartan
