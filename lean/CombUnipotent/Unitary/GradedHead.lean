import CombUnipotent.Unitary.CompactMoment
import CombUnipotent.Orbit.JordanSimilarity

/-! # Choose Jordan heads separately in each grade -/

noncomputable section

namespace BMSZ.TypeA.Induction.Graded
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {T : Module.End ℂ V} {N : Module.End ℂ W} {F E : SYD} {xs : DualPart}

open Jordan
variable {C : Sides V} {D : Sides W} {n m : ℕ} {b : Bool} {P : Submodule ℂ V}

def purePart (C : Sides V) (T : Module.End ℂ V) (n : ℕ) (b : Bool) :=
  ker (T^(n+1)) ⊓ range (C.p b)

structure Part (C : Sides V) (T : Module.End ℂ V) (n : ℕ) (b : Bool)
    (P : Submodule ℂ V) : Prop where
  le : P ≤ purePart C T n b
  disjoint : Disjoint (lower T n) P
  covers : purePart C T n b ≤ lower T n ⊔ P

theorem exists_part (C : Sides V) (T : Module.End ℂ V) (n : ℕ) (b : Bool) :
    ∃ P, Part C T n b P := by
  let U := purePart C T n b
  obtain ⟨S,h⟩ := (lower T n ⊓ U).exists_isCompl
  refine ⟨S ⊓ U,inf_le_right,Submodule.disjoint_def.mpr (fun x hl hp ↦
    Submodule.disjoint_def.mp h.disjoint x ⟨hl,hp.2⟩ hp.1),?_⟩
  have h' : (lower T n ⊓ U) ⊔ S ⊓ U = U := by
    rw [← sup_inf_assoc_of_le _ (inf_le_right : lower T n ⊓ U ≤ U),h.sup_eq_top,top_inf_eq]
  exact (le_of_eq h'.symm).trans (sup_le_sup_right inf_le_left _)

theorem Reverses.ker (h : Reverses C T) {x : V} (hx : x ∈ LinearMap.ker (T^n))
    (b : Bool) : C.p b x ∈ LinearMap.ker (T^n) := by
  rw [mem_ker,← h.powers,mem_ker.mp hx,map_zero]

theorem Reverses.lower (h : Reverses C T) {x : V} (hx : x ∈ Jordan.lower T n)
    (b : Bool) : C.p b x ∈ Jordan.lower T n := by
  rw [lower_eq] at hx ⊢
  refine ⟨h.ker hx.1 b,?_⟩
  obtain ⟨u,hu,_,⟨v,rfl⟩,he⟩ := Submodule.mem_sup.mp hx.2
  rw [← he,map_add,show C.p b (T v) = T (C.p (!b) v) by simpa using h (!b) v]
  exact Submodule.mem_sup.mpr ⟨_,h.ker hu b,_,⟨_,rfl⟩,rfl⟩

theorem Part.grade (p : Part C T n b P) {x : V} (hx : x ∈ P) :
    C.p b x = x ∧ C.p (!b) x = 0 := by
  have he := C.fixed b (p.le hx).2
  exact ⟨he,by rw [← he,C.other]⟩

theorem assemble (h : Reverses C T) {P : Bool → Submodule ℂ V}
    (p : ∀ b, Part C T n b (P b)) : Head T n (P true ⊔ P false) := by
  constructor
  · apply Submodule.disjoint_def.mpr
    intro x hl hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    have hz (b : Bool) := h.lower hl b
    have hu' := (p true).grade hu
    have hv' := (p false).grade hv
    have he := hz true
    have hf := hz false
    rw [map_add,hu'.1,show C.p true v = 0 from hv'.2,add_zero] at he
    rw [map_add,hv'.1,show C.p false u = 0 from hu'.2,zero_add] at hf
    rw [Submodule.disjoint_def.mp (p true).disjoint _ he hu,
      Submodule.disjoint_def.mp (p false).disjoint _ hf hv,add_zero]
  · refine le_antisymm (sup_le (lower_le _ _) (sup_le ((p true).le.trans inf_le_left)
      ((p false).le.trans inf_le_left))) ?_
    intro x hx
    have hh (b : Bool) : C.p b x ∈ lower T n ⊔ P b := (p b).covers ⟨h.ker hx b,⟨_,rfl⟩⟩
    rw [← C.sum x]
    have ht : lower T n ⊔ P true ≤ lower T n ⊔ (P true ⊔ P false) :=
      sup_le_sup_left le_sup_left _
    have hf : lower T n ⊔ P false ≤ lower T n ⊔ (P true ⊔ P false) :=
      sup_le_sup_left le_sup_right _
    exact Submodule.add_mem _ (ht (hh true)) (hf (hh false))

end BMSZ.TypeA.Induction.Graded
