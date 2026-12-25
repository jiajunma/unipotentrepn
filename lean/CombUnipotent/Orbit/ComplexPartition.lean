import CombUnipotent.Orbit.SignedExistence
import CombUnipotent.Orbit.Collapse

/-! # The complex parity condition follows from the skew matrix itself -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {X : Module.End ℂ V} {xs : DualPart} {o : Bool}

/-- The alternating form on a complement of the kernel of a power
is nonsingular. Its dimension is that power's rank. -/
theorem skew_rank_even (h : X ∈ C.g) (n : ℕ) (he : C.ε * (-1)^n = -1) :
    powerRank X n % 2 = 0 := by
  obtain ⟨P,hp⟩ := (ker (X^n)).exists_isCompl
  let Z : LinearMap.BilinForm ℂ V := LinearMap.comp C.B (X^n)
  have hz : (Z.restrict P).Nondegenerate := by
    apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
    intro x hx
    apply Subtype.ext
    refine Submodule.disjoint_def.mp hp.disjoint x.val (show x.val ∈ ker (X^n) from ?_) x.property
    apply mem_ker.mpr
    apply C.nondegenerate.1
    intro y
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (show y ∈ ker (X^n) ⊔ P by
      rw [hp.sup_eq_top]; trivial)
    have hv' : C.B ((X^n) x.val) v = 0 := hx ⟨v,hv⟩
    rw [map_add,hv',add_zero,skew_pow h,mem_ker.mp hu,map_zero,mul_zero]
  have hr := (X^n).finrank_range_add_finrank_ker
  have hd := Submodule.finrank_add_eq_of_isCompl hp
  rw [powerRank,show finrank ℂ (range (X^n)) = finrank ℂ P by omega]
  apply skew_even hz
  intro x y
  change C.B ((X^n) x.val) y.val = -C.B ((X^n) y.val) x.val
  rw [skew_pow h,C.B_swap ((X^n) y.val) x.val,← mul_assoc,mul_comm _ C.ε,he,neg_one_mul]

theorem HasColumns.sorted (hc : HasColumns X xs) : xs.SortedGE := by
  rw [List.sortedGE_iff_pairwise,List.pairwise_iff_getElem]
  intro i j hi hj hij
  have ha := column_antitone X hij.le
  rw [← hc.height,← hc.height] at ha
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
    Option.getD_some] using ha

theorem HasColumns.partition (hc : HasColumns X xs) (h : X ∈ C.g)
    (he : C.ε = if o then 1 else -1) : Partition o xs := by
  refine ⟨hc.sorted,parity_iff_even.mpr fun n hn ↦ ?_⟩
  rw [ranks,← hc n]
  apply skew_rank_even h
  rw [he]
  cases o with
  | false =>
    have hh : Even n := Nat.even_iff.mpr hn
    simp [hh.neg_one_pow]
  | true =>
    have hh : Odd n := Nat.odd_iff.mpr hn
    simp [hh.neg_one_pow]

end BMSZ.Orbit
