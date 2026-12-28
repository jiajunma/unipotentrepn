import CombUnipotent.Theory.WavefrontFibreReflections

/-! # Parabolic transitivity on each intersection of top shape -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}

variable (hp : Isotropic C P) (hs : RowType C s 0) (hk : 0 < finrank ℂ P)
    (hN : RealElement hp.adapted.space N) (hc : HasColumns N ys)

include hs hk hN hc in
theorem align (hx : X ∈ hp.realInductionSet N) (hy : Y ∈ hp.realInductionSet N)
    (ho : RealOrbit C X Y) (ht : HasColumns Y (induceComplex s (finrank ℂ P) ys)) :
    Over C P X Y := by
  obtain ⟨g,hg⟩ := ho
  have hr := (hp.induction_nilpotent hN hc.kill hy).1
  have ha := ht.height 0
  have hb := ht.height 1
  have hd := ht.height 2
  let d := collapsed (orthogonal s) (finrank ℂ P) (first ys)
  change d.a = column Y 0 at ha
  change d.b = column Y 1 at hb
  change d.c = column Y 2 at hd
  dsimp only [d,collapsed] at ha hb hd
  by_cases h : first ys ≤ finrank ℂ P
  · have hx' := at_zero hp hN hx
    have hy' := at_zero hp hN hy
    rw [ite_eq_left h] at ha hb
    split at ha
    · rename_i he
      rw [ite_eq_left he] at hb
      simp only [Bool.and_eq_true,beq_iff_eq] at he
      have hε : C.ε = 1 := by rw [hs.sign,ite_eq_left he.1]
      refine orthogonal_case hg hx' ⟨hr.skew,hr.real,hp.real,hy'.sub,ha.symm,?_,?_,hy'.iso⟩ hε
      · rw [← hb]
        exact Nat.sub_lt hk (by decide)
      intro x y
      change C.B x y = C.B y x
      rw [C.B_swap x y,hε,one_mul]
    exact single hg hx' hy' ha.symm
  rw [ite_eq_right h] at ha hb hd
  have he : finrank ℂ (ker Y) = finrank ℂ (ker N) := by
    rw [← level_zero,← hc.first_eq]
    change column Y 0 = first ys
    split at ha <;> exact ha.symm
  have hg' : finrank ℂ (ker X) = finrank ℂ (ker N) := by
    have hr := (show RealOrbit C X Y from ⟨g,hg⟩).ranks 1
    rw [powerRank,powerRank,pow_one,pow_one] at hr
    have := X.finrank_range_add_finrank_ker
    have := Y.finrank_range_add_finrank_ker
    omega
  have hx' := at_one hp hN hx hg'
  have hy' := at_one hp hN hy he
  split at hb
  · rename_i hl
    rw [ite_eq_left hl] at hd
    simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at hl
    have hε : C.ε = -1 := by rw [hs.sign,hl.1]; rfl
    refine symplectic_case hg hx' ⟨hr.skew,hr.real,hp.real,hy'.sub,hb.symm,?_,?_,hy'.iso⟩ hε
    · rw [← hd]
      exact Nat.sub_lt hk (by decide)
    intro x y
    rw [pow_one,eq_neg_of_add_eq_zero_left (hr.skew x y),C.B_swap (Y y) x,hε,neg_one_mul,neg_neg]
  exact single hg hx' hy' hb.symm

end BMSZ.Theory.WavefrontRow.Incidence
