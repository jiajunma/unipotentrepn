import CombUnipotent.Unitary.GradedRanks

/-! # Reading a signed diagram from the two projected power ranks -/

noncomputable section

namespace BMSZ.TypeA.Induction.Graded
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {T : Module.End ℂ V} {N : Module.End ℂ W} {F E : SYD} {xs : DualPart}

variable {C : Sides V} {D : Sides W}

section
variable [FiniteDimensional ℂ V]

theorem Reverses.bound (h : Reverses C T) (i : ℕ) :
    eqPair (Orbit.column T (i+1)) + ranks C T (i+2) ≤ ranks C T i := by
  have hl := Submodule.finrank_mono (end_le h i true)
  have hr := Submodule.finrank_mono (end_le h i false)
  have hx := step C T i true
  have hy := step C T i false
  have hu := step C T (i+1) true
  have hv := step C T (i+1) false
  have hc := h.column (i+1)
  change finrank ℂ (ends C T (i+1) false) ≤ finrank ℂ (ends C T i true) at hl
  change finrank ℂ (ends C T (i+1) true) ≤ finrank ℂ (ends C T i false) at hr
  rw [show i+2 = i+1+1 from rfl]
  simp only [ranks,eqPair,Prod.le_def,Prod.fst_add,Prod.snd_add]
  omega

theorem Reverses.admissible (h : Reverses C T) (ht : HasColumns T E.cols) :
    Profile.SameSize E (ranks C T) ∧ Profile.Admissible E (ranks C T) := by
  constructor
  · intro i
    rw [h.total,ht,powers_total]
    rfl
  · intro i
    have he : rows (E.drop (i+1)) = Orbit.column T (i+1) := by
      rw [← first_cols,drop_columns,← ht.height]
      simp [first,List.getD]
    rw [he]
    exact h.bound i

end

/-- Row signs are read at the generating ends of the strings. -/
structure Label (C : Sides V) (T : Module.End ℂ V) (F : SYD) : Prop where
  odd : Reverses C T
  shape : HasColumns T F.cols
  powers : Induction.powers F = ranks C T

theorem Label.sig (h : Label C T F) : F.sig = signature C := by
  rw [← powers_zero,h.powers,ranks_zero]

theorem Label.unique (h : Label C T F) (k : Label D N E) (hc : F.cols = E.cols)
    (he : ranks C T = ranks D N) : F = E :=
  powers_ext hc (fun i ↦ congrFun (h.powers.trans (he.trans k.powers.symm)) i)

theorem read [FiniteDimensional ℂ V] (h : Reverses C T) (ht : HasColumns T E.cols) :
    ∃! F, F.cols = E.cols ∧ Label C T F := by
  obtain ⟨F,⟨he,hp⟩,_⟩ := Profile.recognition.mpr (h.admissible ht)
  have hj : Label C T F := ⟨h,he.symm ▸ ht,hp⟩
  exact ⟨F,⟨he,hj⟩,fun _ hk ↦ hk.2.unique hj (hk.1.trans he.symm) rfl⟩

end BMSZ.TypeA.Induction.Graded
