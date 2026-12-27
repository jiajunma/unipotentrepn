import CombUnipotent.Unitary.GradedDescent

/-! # Incidence for the compact moment maps on the ordinary tensor polarization -/

noncomputable section

namespace BMSZ.TypeA.Induction.Graded
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {T : Module.End ℂ V} {N : Module.End ℂ W} {F E : SYD} {xs : DualPart}

variable {C : Sides V} {D : Sides W}

def sourceProj (h : Reverses C T) (b : Bool) : Module.End ℂ (range T) :=
  ((C.p (!b)).comp (range T).subtype).codRestrict _ fun x ↦ by
    obtain ⟨y,hy⟩ := x.property
    exact ⟨C.p b y,by change _ = C.p (!b) x.val; rw [← hy,h]⟩

def sourceSides (h : Reverses C T) : Sides (range T) where
  p := sourceProj h
  same b x := Subtype.ext (C.same (!b) x.val)
  other b x := Subtype.ext (C.other (!b) x.val)
  sum x := Subtype.ext ((add_comm _ _).trans (C.sum x.val))

theorem factor (h : Reverses C T) :
    Edge C (sourceSides h) (range T).subtype T.rangeRestrict where
  flip _ _ := rfl
  same b x := Subtype.ext (h b x)

/-- Use the small dual as W so that its dual carries the original
small group action. Both labels use the generating end convention. -/
def Incidence (F E : SYD) : Prop :=
  E.cols = cols F.tail ∧
  ∃ (V W : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : AddCommGroup W) (_ : Module ℂ W)
    (_ : FiniteDimensional ℂ V) (_ : FiniteDimensional ℂ W)
    (C : Sides V) (D : Sides W) (A : W →ₗ[ℂ] V) (B : V →ₗ[ℂ] W),
    Edge C D A B ∧ finrank ℂ (range (A.comp B)) = finrank ℂ W ∧
    Label C (A.comp B) F ∧ Label D.dual (B.comp A).dualMap E

theorem Incidence.forced (h : Incidence F E) : E = oppose F.tail := by
  obtain ⟨hc,V,W,_,_,_,_,_,_,C,D,A,B,k,hd,hf,he⟩ := h
  exact k.forced hf hd he hc

theorem Incidence.corrected (h : Incidence F (oppose E)) : E = F.tail := by
  simpa using congrArg oppose h.forced

theorem Incidence.unique {L : SYD} (h : Incidence F E) (k : Incidence F L) : E = L :=
  h.forced.trans k.forced.symm

theorem incidence_of_label {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {C : Sides V} {T : Module.End ℂ V} (h : Label C T F) :
    Incidence F E ↔ E = oppose F.tail := by
  refine ⟨Incidence.forced,fun he ↦ ?_⟩
  subst E
  exact ⟨oppose_cols _,V,range T,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,C,sourceSides h.odd,(range T).subtype,T.rangeRestrict,
    factor h.odd,rfl,h,(factor h.odd).transpose_source h rfl⟩

end BMSZ.TypeA.Induction.Graded
