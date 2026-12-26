import CombUnipotent.Orbit.ComplexLevi
import CombUnipotent.Orbit.PolynomialRank

/-! # Open density of a simultaneous rank maximum on the induction locus -/

noncomputable section

namespace BMSZ.Orbit.Levi
open Module LinearMap ClassicalSpace Zariski

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {xs bs : DualPart}
  {T S : Module.End ℂ V} {A : Set (Module.End ℂ V)}

/-- The inverse image of the given two Levi orbits in the parabolic. -/
def locus (C : ClassicalSpace V) (P : Submodule ℂ V) (xs bs : DualPart) :=
  {T | T ∈ C.g ∧ Flag C T xs bs P}

/-- A translate of the nilradical inside the parabolic. -/
def fibre (C : ClassicalSpace V) (P : Submodule ℂ V) (T : Module.End ℂ V) :=
  {S | S ∈ C.g ∧ SameBlocks C P S T}

theorem fibre_mem (ht : T ∈ C.g) (P : Submodule ℂ V) : T ∈ fibre C P T :=
  ⟨ht,fun _ _ ↦ rfl,fun x _ ↦ by rw [sub_self]; exact P.zero_mem⟩

theorem SameBlocks.trans {U : Module.End ℂ V} (h : SameBlocks C P U S) (k : SameBlocks C P S T) :
    SameBlocks C P U T := by
  refine ⟨fun x hx ↦ (h.first x hx).trans (k.first x hx),fun x hx ↦ ?_⟩
  rw [← sub_add_sub_cancel (U x) (S x) (T x)]
  exact P.add_mem (h.second _ hx) (k.second _ hx)

variable [FiniteDimensional ℂ V]

theorem fibre_le (h : T ∈ locus C P xs bs) : fibre C P T ⊆ locus C P xs bs :=
  fun _ hu ↦ ⟨hu.1,hu.2.flag h.1 hu.1 h.2⟩

theorem MaximalAt.fixed (h : MaximalAt C T xs bs P) (hs : S ∈ locus C P xs bs) :
    ∃ U, MaximalAt C U xs bs P ∧ SameBlocks C P U S := by
  obtain ⟨f,hf,_,he⟩ := h.2.1.align hs.2 h.1 hs.1
  have hg := skew_transport (f := f) (D := C) h.1 hf
  have hi (x) : (f.conj T) (f x) = f (T x) := by
    change f (T (f.symm (f x))) = _
    rw [f.symm_apply_apply]
  exact ⟨_,⟨hg,he.flag hs.1 hg hs.2,fun U hu k i ↦
    (h.2.2 _ hu k i).trans_eq (Jordan.ranks_of_similar hi i)⟩,he⟩

omit [FiniteDimensional ℂ V] in
theorem MaximalAt.ranks (h : MaximalAt C T xs bs P) (hs : S ∈ locus C P xs bs) :
    MaximalAt C S xs bs P ↔ ∀ i, powerRank T i ≤ powerRank S i :=
  ⟨fun k ↦ k.2.2 _ h.1 h.2.1,fun g ↦ ⟨hs.1,hs.2,fun U hu k i ↦ (h.2.2 U hu k i).trans (g i)⟩⟩

theorem MaximalAt.generic_line (h : MaximalAt C T xs bs P) (hx : xs.SortedGE) (hb : bs.SortedGE)
    (hs : S ∈ locus C P xs bs) :
    ∃ v, {z : ℂ | ¬ (S + z • v ∈ fibre C P S ∧ MaximalAt C (S + z • v) xs bs P)}.Finite := by
  obtain ⟨U,hu,he⟩ := h.fixed hs
  have hn : IsNilpotent U := ⟨_,hu.2.1.kill hu.1 hx hb⟩
  obtain ⟨f,hf,hf',hr⟩ := certificate (S := U) hn (fun _ ↦ le_rfl)
  refine ⟨U-S,(line_finite (x := S) (v := U-S) (z := 1) hf (by simp [hf'])).subset ?_⟩
  intro z hz
  by_contra hn'
  have hg : S + z • (U-S) ∈ fibre C P S :=
    ⟨C.g.add_mem hs.1 (C.g.smul_mem _ (C.g.sub_mem hu.1 hs.1)),he.line z⟩
  exact hz ⟨hg,(hu.ranks (fibre_le hs hg)).mpr (hr _ hn')⟩

/-- This applies both to the complete locus and to every affine
fibre with the two endomorphisms fixed. -/
theorem MaximalAt.open_dense (h : MaximalAt C T xs bs P) (hx : xs.SortedGE) (hb : bs.SortedGE)
    (ha : A ⊆ locus C P xs bs) (hf : ∀ S ∈ A, fibre C P S ⊆ A) :
    OpenIn A {S | S ∈ A ∧ MaximalAt C S xs bs P} ∧
    DenseIn A {S | S ∈ A ∧ MaximalAt C S xs bs P} := by
  have hn : IsNilpotent T := ⟨_,h.2.1.kill h.1 hx hb⟩
  constructor
  · refine ⟨_,ranks_open hn,?_⟩
    ext S
    exact and_congr_right fun hs ↦ h.ranks (ha hs)
  · refine dense_of_lines (fun _ hs ↦ hs.1) fun S hs ↦ ?_
    obtain ⟨v,hv⟩ := h.generic_line hx hb (ha hs)
    exact ⟨v,hv.subset fun _ hn hk ↦ hn ⟨hf _ hs hk.1,hk.2⟩⟩

end BMSZ.Orbit.Levi
