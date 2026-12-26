import CombUnipotent.Orbit.LeviMaximum

/-! # Orbit induction for the full complex isometry group -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap ClassicalSpace Zariski

theorem Zariski.DenseIn.meet {E : Type*} [AddCommGroup E] [Module ℂ E]
    {A U B : Set E} (h : DenseIn A B) (hu : OpenIn A U) (hn : U.Nonempty) :
    (B ∩ U).Nonempty := by
  obtain ⟨W,hw,rfl⟩ := hu
  obtain ⟨x,hx,hxw⟩ := hn
  let : TopologicalSpace E := topology _
  obtain ⟨y,hy,hb⟩ := mem_closure_iff.mp (h.2 hx) _ hw hxw
  exact ⟨y,hb,h.1 hb,hy⟩

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {T S : Module.End ℂ V} {P : Submodule ℂ V} {A : Set (Module.End ℂ V)}
  {xs bs : DualPart} {o : Bool}

/-- The group of Construction includes both orthogonal components. -/
def FullOrbit (C : ClassicalSpace V) (T S : Module.End ℂ V) : Prop :=
  ∃ f ∈ C.isometryGroup, ∀ x, S (f x) = f (T x)

theorem FullOrbit.skew (h : FullOrbit C T S) (ht : T ∈ C.g) : S ∈ C.g := by
  obtain ⟨f,hf,hi⟩ := h
  intro x y
  obtain ⟨x,rfl⟩ := f.surjective x
  obtain ⟨y,rfl⟩ := f.surjective y
  rw [hi,hi,hf,hf]
  exact ht x y

theorem FullOrbit.symm (h : FullOrbit C T S) : FullOrbit C S T := by
  obtain ⟨f,hf,hi⟩ := h
  refine ⟨f⁻¹,C.isometryGroup.inv_mem hf,fun x ↦ ?_⟩
  change T (f.symm x) = f.symm (S x)
  apply f.injective
  rw [← hi,f.apply_symm_apply,f.apply_symm_apply]

theorem FullOrbit.columns (h : FullOrbit C T S) (hc : HasColumns T xs) : HasColumns S xs := by
  obtain ⟨f,_,hi⟩ := h
  exact fun i ↦ (Jordan.ranks_of_similar hi i).symm.trans (hc i)

namespace Levi

/-- Literal nonempty relatively open subset in the definition (9.33). -/
def ContainsOpen (C : ClassicalSpace V) (T : Module.End ℂ V) (A : Set (Module.End ℂ V)) : Prop :=
  ∃ U, OpenIn A U ∧ U.Nonempty ∧ ∀ S ∈ U, FullOrbit C T S

variable [FiniteDimensional ℂ V]

theorem cm_generic (hp : Partition o xs) (hb : bs.SortedGE)
    (he : C.ε = if o then 1 else -1) (ha : A ⊆ locus C P xs bs)
    (hn : A.Nonempty) (hf : ∀ S ∈ A, fibre C P S ⊆ A) :
    OpenIn A {S | S ∈ A ∧ HasColumns S (glInduce o xs bs)} ∧
    DenseIn A {S | S ∈ A ∧ HasColumns S (glInduce o xs bs)} := by
  have h := (ha hn.some_mem).2
  obtain ⟨T,_,hm⟩ := cm_over hp hb he h.null h.block.size.symm
    ((glRaw_sum _ _).symm.trans h.size)
  have hi : {S | S ∈ A ∧ HasColumns S (glInduce o xs bs)} =
      {S | S ∈ A ∧ MaximalAt C S xs bs P} :=
    Set.ext fun S ↦ and_congr_right fun hs ↦ (cm_maximal_iff hp hb he (ha hs)).symm
  rw [hi]
  exact hm.open_dense hp.sorted hb ha hf

theorem cm_intersection (hp : Partition o xs) (hb : bs.SortedGE)
    (he : C.ε = if o then 1 else -1) (ha : A ⊆ locus C P xs bs)
    (hn : A.Nonempty) (hf : ∀ S ∈ A, fibre C P S ⊆ A)
    (ht : T ∈ C.g) (hc : HasColumns T (glInduce o xs bs)) :
    OpenIn A {S | S ∈ A ∧ FullOrbit C T S} ∧
    DenseIn A {S | S ∈ A ∧ FullOrbit C T S} := by
  have hi : {S | S ∈ A ∧ FullOrbit C T S} = {S | S ∈ A ∧ HasColumns S (glInduce o xs bs)} :=
    Set.ext fun S ↦ and_congr_right fun hs ↦ nilpotent_isometry rfl ht (ha hs).1 hc
  rw [hi]
  exact cm_generic hp hb he ha hn hf

/-- Arbitrary classical collapse for an arbitrary nilpotent GL block.
The open subset condition alone determines all power ranks. -/
theorem cm_iff (hp : Partition o xs) (hb : bs.SortedGE)
    (he : C.ε = if o then 1 else -1) (ha : A ⊆ locus C P xs bs)
    (hn : A.Nonempty) (hf : ∀ S ∈ A, fibre C P S ⊆ A) :
    ContainsOpen C T A ↔ T ∈ C.g ∧ HasColumns T (glInduce o xs bs) := by
  have h := cm_generic hp hb he ha hn hf
  constructor
  · rintro ⟨U,hu,hn',ho⟩
    obtain ⟨S,⟨hs,hc⟩,hu'⟩ := h.2.meet hu hn'
    have hi := (ho S hu').symm
    exact ⟨hi.skew (ha hs).1,hi.columns hc⟩
  rintro ⟨ht,hc⟩
  have ha' : OpenIn A A := ⟨Set.univ,(topology _).isOpen_univ,by simp⟩
  exact ⟨_,h.1,(h.2.meet ha' hn).mono Set.inter_subset_left,fun S hs ↦
    (nilpotent_isometry rfl ht (ha hs.1).1 hc).mpr hs.2⟩

theorem cm_dense_iff (hp : Partition o xs) (hb : bs.SortedGE)
    (he : C.ε = if o then 1 else -1) (ha : A ⊆ locus C P xs bs)
    (hn : A.Nonempty) (hf : ∀ S ∈ A, fibre C P S ⊆ A) :
    DenseIn A {S | S ∈ A ∧ FullOrbit C T S} ↔
      T ∈ C.g ∧ HasColumns T (glInduce o xs bs) := by
  constructor
  · intro hd
    have h := cm_generic hp hb he ha hn hf
    have ha' : OpenIn A A := ⟨Set.univ,(topology _).isOpen_univ,by simp⟩
    obtain ⟨S,⟨_,ho⟩,hs,hc⟩ := hd.meet h.1 ((h.2.meet ha' hn).mono Set.inter_subset_left)
    exact ⟨ho.symm.skew (ha hs).1,ho.symm.columns hc⟩
  exact fun ⟨ht,hc⟩ ↦ (cm_intersection hp hb he ha hn hf ht hc).2

end Levi
end BMSZ.Orbit
