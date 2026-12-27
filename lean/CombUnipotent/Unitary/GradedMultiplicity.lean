import CombUnipotent.Unitary.GradedHead

/-! # Compute the multiplicities at the generating ends of the graded Jordan strings -/

noncomputable section

namespace BMSZ.TypeA.Induction.Graded
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {T : Module.End ℂ V} {N : Module.End ℂ W} {F E : SYD} {xs : DualPart}

open Jordan
variable {C : Sides V} {D : Sides W} {n m : ℕ} {b : Bool} {P : Submodule ℂ V}

theorem Part.split (p : Part C T n b P) (h : Reverses C T) :
    ends C T (n+1) (!b) ⊔ P.map (T^n) = ends C T n b := by
  refine le_antisymm (sup_le (end_le h n b) ?_) ?_
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨mem_ker.mpr ?_,⟨x,by rw [comp_apply,(p.grade hx).1]⟩⟩
    rw [← mul_apply_eq_comp,← pow_succ']
    exact (p.le hx).1
  · rintro _ ⟨hk,⟨x,rfl⟩⟩
    have hx : C.p b x ∈ purePart C T n b := by
      refine ⟨mem_ker.mpr ?_,⟨_,rfl⟩⟩
      rw [pow_succ',Module.End.mul_eq_comp,comp_apply]
      exact hk
    obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp (p.covers hx)
    rw [comp_apply,← he,map_add]
    refine Submodule.mem_sup.mpr ⟨_,?_,_,⟨_,hz,rfl⟩,rfl⟩
    rw [ends,h.image_eq,move_succ,move_flip,Bool.not_not]
    refine ⟨hy.1,hy.2,⟨(T^n) y,?_⟩⟩
    have sub : y = C.p b x - z := eq_sub_of_add_eq he
    rw [h.powers,sub,map_sub,C.same,(p.grade hz).1]

theorem Part.separate (p : Part C T n b P) :
    Disjoint (ends C T (n+1) (!b)) (P.map (T^n)) := by
  apply Submodule.disjoint_def.mpr
  rintro _ he ⟨x,hx,rfl⟩
  have hx' : x ∈ lower T n := ⟨he.1,range_comp_le_range _ _ he.2⟩
  rw [Submodule.disjoint_def.mp p.disjoint _ hx' hx,map_zero]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem Part.dim (p : Part C T n b P) (h : Reverses C T) :
    finrank ℂ (ends C T (n+1) (!b)) + finrank ℂ P = finrank ℂ (ends C T n b) := by
  have he := Hermitian.dim_sup p.separate
  have hd := Parabolic.dim_image P (T^n)
  have hd' : Disjoint (ker (T^n)) P := p.disjoint.mono_left (lower_small T n)
  rw [p.split h] at he
  rw [hd'.eq_bot,finrank_bot,add_zero] at hd
  rw [hd] at he
  exact he.symm

theorem multiplicities (h : Label C T F) {P : Bool → Submodule ℂ V}
    (p : ∀ b, Part C T n b (P b)) :
    (finrank ℂ (P true),finrank ℂ (P false)) = value F n := by
  have ht := (p true).dim h.odd
  have hf := (p false).dim h.odd
  have ha := step C T n true
  have hb := step C T n false
  have hc := step C T (n+1) true
  have hd := step C T (n+1) false
  have he := Profile.head_value F n
  have hm : rows (F.drop (n+1)) = Orbit.column T (n+1) := by
    rw [← first_cols,drop_columns,← h.shape.height]
    simp [first,List.getD]
  rw [h.powers,hm,← h.odd.column] at he
  simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add,ranks,eqPair] at he ⊢
  rw [show (!true) = false by rfl] at ht
  rw [show (!false) = true by rfl] at hf
  rw [show n+1+1 = n+2 by omega] at hc hd
  omega

end BMSZ.TypeA.Induction.Graded
