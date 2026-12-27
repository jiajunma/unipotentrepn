import CombUnipotent.Analysis.SphericalRootsAtlas

/-! # Triviality of compact subgroups in the triangular coordinates -/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory Filter Topology

variable {r n : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G] {B K : Subgroup G}

/-- A locally compact subgroup is closed in a Hausdorff topological group. -/
theorem closed_of_lc (B : Subgroup G) [LocallyCompactSpace B] : IsClosed (B : Set G) := by
  obtain ⟨U,hu,hn⟩ := exists_compact_mem_nhds (1 : B)
  obtain ⟨V,hv,ho,h1⟩ := mem_nhds_iff.mp hn
  obtain ⟨W,hw,rfl⟩ := isOpen_induced_iff.mp ho
  have hh : W ∩ closure (B : Set G) ⊆ (B : Set G) := by
    have h : W ∩ (B : Set G) ⊆ Subtype.val '' U :=
      fun g hg ↦ ⟨⟨g,hg.2⟩,hv hg.1,rfl⟩
    exact hw.inter_closure.trans ((closure_minimal h
      (hu.image continuous_subtypeVal).isClosed).trans
      (by rintro _ ⟨x,_,rfl⟩; exact x.prop))
  apply isClosed_of_closure_subset
  intro x hx
  have h₁ : (1:G) ∈ W := h1
  have hn' : x ∈ (fun y : G ↦ y⁻¹*x) ⁻¹' W := by simpa
  obtain ⟨y,hy,hb⟩ := mem_closure_iff.mp hx _
    (hw.preimage (show Continuous fun y : G ↦ y⁻¹*x by fun_prop)) hn'
  have hz : y⁻¹ * x ∈ B.topologicalClosure :=
    B.topologicalClosure.mul_mem (B.topologicalClosure.inv_mem (subset_closure hb)) hx
  simpa using B.mul_mem hb (hh (show y⁻¹*x ∈ W ∩ closure (B : Set G) from ⟨hy,hz⟩))

omit [IsTopologicalGroup G] [T2Space G] in
theorem compact_increment {S : Set G} (hs : IsCompact S) (h₁ : (1:G) ∈ S)
    (h : ∀ x ∈ S, ∀ y ∈ S, x*y ∈ S)
    (f : G → ℝ) (hf : Continuous f)
    (hm : ∀ x ∈ S, ∀ y ∈ S, f (x*y) = f x + f y) :
    ∀ x ∈ S, f x = 0 := by
  obtain ⟨u,hu,hmax⟩ := hs.exists_isMaxOn (Set.nonempty_of_mem h₁) hf.continuousOn
  obtain ⟨v,hv,hmin⟩ := hs.exists_isMinOn (Set.nonempty_of_mem h₁) hf.continuousOn
  intro x hx
  have he : f (u*x) ≤ f u := hmax (h u hu x hx)
  have hk : f v ≤ f (v*x) := hmin (h v hv x hx)
  rw [hm u hu x hx] at he
  rw [hm v hv x hx] at hk
  linarith

namespace Triangular.Chart
variable {w : Coord r → Coord n} (C : Chart G w)

omit [IsTopologicalGroup G] [T2Space G] in
include C in
theorem compact_trivial {S : Set G} (hs : IsCompact S) (h₁ : (1:G) ∈ S)
    (h : ∀ x ∈ S, ∀ y ∈ S, x*y ∈ S) (x : G) (hx : x ∈ S) : x = 1 := by
  have hd (x : G) (hx : x ∈ S) : C.H x = 0 := by
    ext i
    exact compact_increment hs h₁ h (fun g ↦ C.H g i)
      ((continuous_apply i).comp C.H_cont) (fun a _ b _ ↦ congrFun (C.H_mul a b) i) x hx
  let f (i : Fin n) (x : G) := (C.split.symm x).2 i
  have hz (i : Fin n) : ∀ y ∈ S, f i y = 0 := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      apply compact_increment hs h₁ h (f i)
        ((continuous_apply i).comp C.split.symm.continuous.snd)
      intro a ha b hb
      have he := C.right b 0 i (C.split.symm a).2 0 (fun j hj ↦ ih j hj a ha)
      have hh : C.split (0,(C.split.symm a).2) = a := by
        rw [← hd a ha,H,Prod.mk.eta,C.split.apply_symm_apply]
      simp only [hh,C.one,one_mul,Pi.zero_apply,sub_zero] at he
      exact sub_eq_iff_eq_add'.mp he
  have he : C.split.symm x = (0,0) :=
    Prod.ext (hd x hx) (funext fun i ↦ hz i x hx)
  rw [← C.one,← he,C.split.apply_symm_apply]

end Triangular.Chart
end BMSZ.Analysis.Positive
