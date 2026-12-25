import CombUnipotent.Orbit.GradeVector

/-! # Extending a matching of J and L to full rank -/

noncomputable section

namespace BMSZ.Orbit.FormGraph
open Module LinearMap ClassicalSpace Hermitian

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W}
  {R T : Submodule ℂ (V × W)}

theorem perpendicular {P : Submodule ℂ V} (h : Adapted C P)
    {x y : V} (hx : x ∈ P) (hy : y ∈ C.B.orthogonal P) : C.h x y = 0 :=
  h.perp.real _ hy _ (h.cartan _ hx)

theorem add_both (F : ClassicalSpace V) (a b c d : V) : F.h (a+b) (c+d) =
    F.h a c + F.h a d + (F.h b c + F.h b d) := by simp [ClassicalSpace.h]

theorem orthogonal_sum (h : FormGraph C D R) (k : FormGraph C D T)
    (ht : T ≤ (C.B.orthogonal (range (left R))).prod (D.B.orthogonal (range (right R)))) :
    FormGraph C D (R ⊔ T) := by
  refine ⟨h.eps,h.dot,?_,?_,?_⟩
  · intro x hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    simp only [Prod.fst_add,Prod.snd_add,map_add]
    exact Submodule.add_mem_sup (h.real u hu) (k.real v hv)
  · intro x hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    simp only [Prod.fst_add,Prod.snd_add,map_add]
    exact Submodule.add_mem_sup (h.cartan u hu) (k.cartan v hv)
  · intro x hx y hy
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨w,hw,z,hz,rfl⟩ := Submodule.mem_sup.mp hy
    have h₁ (u : V × W) (hu : u ∈ R) (v : V × W) (hv : v ∈ T) :
        C.h u.1 v.1 = 0 :=
      perpendicular h.left_space ⟨⟨u,hu⟩,rfl⟩ (ht hv).1
    have h₂ (u : V × W) (hu : u ∈ R) (v : V × W) (hv : v ∈ T) :
        D.h u.2 v.2 = 0 :=
      perpendicular h.right_space ⟨⟨u,hu⟩,rfl⟩ (ht hv).2
    have h₃ : C.h v.1 w.1 = 0 := by rw [← C.h_conj,h₁ w hw v hv,map_zero]
    have h₄ : D.h v.2 w.2 = 0 := by rw [← D.h_conj,h₂ w hw v hv,map_zero]
    rw [Prod.fst_add,Prod.fst_add,Prod.snd_add,Prod.snd_add,add_both,add_both,h.metric _ hu _ hw,
      k.metric _ hv _ hz,h₁ _ hu _ hz,h₂ _ hu _ hz,h₃,h₄]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem enlarge (h : FormGraph C D R) (hz : C.gradingSignature = D.gradingSignature)
    (hn : finrank ℂ R < finrank ℂ V) :
    ∃ T : Submodule ℂ (V × W), R < T ∧ FormGraph C D T := by
  have hd := Submodule.finrank_add_eq_of_isCompl h.left_space.compl
  rw [finrank_range_of_inj h.fst_inj] at hd
  obtain ⟨a,x,y,hx,hy⟩ := match_grade (h.remaining hz) h.dot (by omega)
  let T := ℂ ∙ (x.val,y.val) ⊔ ℂ ∙ (C.J x.val,D.J y.val)
  have ht : FormGraph C D T := generated h.eps h.dot hx.ambient hy.ambient
  have ho : T ≤ (C.B.orthogonal (range (left R))).prod (D.B.orthogonal (range (right R))) := by
    refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨x.prop,y.prop⟩)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
    exact ⟨h.left_space.perp.real _ x.prop,h.right_space.perp.real _ y.prop⟩
  refine ⟨R ⊔ T,lt_of_le_not_ge le_sup_left ?_,h.orthogonal_sum ht ho⟩
  intro hl
  have hm : (x.val,y.val) ∈ R :=
    hl (Submodule.mem_sup_right (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
  have hx' : x.val ∈ range (left R) := ⟨⟨_,hm⟩,rfl⟩
  exact hx.ne (Subtype.ext (Submodule.disjoint_def.mp h.left_space.compl.disjoint _ hx' x.prop))

/-- A prescribed matching on any adapted summand may be kept fixed. -/
theorem full (h : FormGraph C D R) (hz : C.gradingSignature = D.gradingSignature) :
    ∃ T : Submodule ℂ (V × W), R ≤ T ∧ FormGraph C D T ∧ finrank ℂ T = finrank ℂ V := by
  classical
  let P (n : ℕ) := ∃ T : Submodule ℂ (V × W), R ≤ T ∧ FormGraph C D T ∧ finrank ℂ T = n
  have bound {T} (h : FormGraph C D T) : finrank ℂ T ≤ finrank ℂ V :=
    LinearMap.finrank_le_finrank_of_injective h.fst_inj
  have h₀ : P (finrank ℂ R) := ⟨R,le_rfl,h,rfl⟩
  obtain ⟨T,hr,ht,hd⟩ := Nat.findGreatest_spec (bound h) h₀
  refine ⟨T,hr,ht,le_antisymm (bound ht) (le_of_not_gt fun hn ↦ ?_)⟩
  obtain ⟨U,hu,hg⟩ := ht.enlarge hz hn
  have hm := Nat.le_findGreatest (bound hg) (show P (finrank ℂ U) from
    ⟨U,hr.trans hu.le,hg,rfl⟩)
  exact (Submodule.finrank_lt_finrank_of_lt hu).not_ge (hm.trans_eq hd.symm)

end BMSZ.Orbit.FormGraph
