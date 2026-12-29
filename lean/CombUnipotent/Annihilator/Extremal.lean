import CombUnipotent.Annihilator.Corner

/-! # The corner identity for a single extremal translation -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module BMSZ.Theory TypeAPacket RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice} {T : Tensors Q}
    {I J : Type} {Y : HighestLabels B I}
    {f : T.F} {c : Central R} {lam : B.Weight} {q p : Q.Q}

namespace Tensors.Isolates

variable (h : T.Isolates c lam q p f)

include h

theorem filter :
    (T.weights f).filter (fun β ↦ c.χ (lam + q.val + β.val) = c.χ (lam + p.val)) =
      {p - q} := by
  have e : (T.weights f).filter (fun β ↦ c.χ (lam + q.val + β.val) = c.χ (lam + p.val)) =
      (T.weights f).filter (· = p-q) := by
    apply Multiset.filter_congr
    intro β hβ
    refine ⟨h.2 β hβ,?_⟩
    rintro rfl
    simp [add_assoc]
  rw [e,Multiset.filter_eq',h.1]
  simp

theorem shifted {l : List B.Weight}
    (hl : (l : Multiset B.Weight) = (T.weights f).map fun β ↦ lam + q.val + β.val) :
    (l : Multiset B.Weight).filter (fun a ↦ c.χ a = c.χ (lam+p.val)) = {lam+p.val} := by
  rw [hl,Multiset.filter_map]
  simp only [Function.comp_def,h.filter,Multiset.map_singleton]
  simp [add_assoc]

theorem value {M : J → Fibre D.U} (P : Products T M) (live : ∀ j, Nontrivial (M j).V)
    (x : Coh (P.system c.χ lam)) :
    Products.project M (c.χ (lam+p.val)) (P.tensor f (x.val q)) = x.val p := by
  let π := Products.project M (c.χ (lam+p.val))
  let a (β : Q.Q) := c.χ (lam + q.val + β.val) = c.χ (lam + p.val)
  let y (β : Q.Q) := π (x.val (q+β))
  have hz : (((T.weights f).filter fun β ↦ ¬ a β).map y).sum = 0 := by
    apply Multiset.sum_eq_zero
    intro z hz
    obtain ⟨β,hb,rfl⟩ := Multiset.mem_map.mp hz
    apply Products.project_kill M _ live _ _ (x.prop.1 (q+β))
    intro he
    exact (Multiset.mem_filter.mp hb).2 (by simpa [a,add_assoc] using he.symm)
  have ht : P.tensor f (x.val q) = ((T.weights f).map (fun β ↦ x.val (q+β))).sum :=
    x.prop.2 f q
  rw [ht,map_multiset_sum,Multiset.map_map]
  change ((T.weights f).map y).sum = _
  rw [← Multiset.filter_add_not a (T.weights f),Multiset.map_add,Multiset.sum_add,hz,add_zero,
    show (T.weights f).filter a = {p-q} from h.filter]
  simp only [Multiset.map_singleton,Multiset.sum_singleton,y,add_sub_cancel]
  exact Products.project_keep _ _ _ (x.prop.1 _)

end Tensors.Isolates

namespace Standards
variable (Z : Standards R Y)
    [H : BMSZ.LocalAssumptions.VermaFiltration Z T]
    [E : BMSZ.LocalAssumptions.VermaEndomorphisms Z]
    [K : BMSZ.LocalAssumptions.VermaKernel Z c]

omit E K in
include H in
theorem through (h : T.Isolates c lam q p f)
    {U : J → Fibre D.U} (P : Products T U) :
    Nonempty (Through (Arrays.tensor (P.action f) (Z.obj (lam+q.val)))
      (Z.obj (lam+p.val)) (c.χ (lam+p.val))) := by
  obtain ⟨l,hl,s⟩ := H.filtration f (lam+q.val) _ (P.basis f) (P.action f) (P.degree f) _
    (Arrays.realization _ _)
  exact Isolation.through c.χ (Z.over c) s _ (h.shifted hl)

omit K in
include H E in
theorem verma_corner (h : T.Isolates c lam q p f)
    {U : J → Fibre D.U} (P : Products T U) :
    Nonempty (Corner (P.action f) (Z.obj (lam+q.val)) (c.χ (lam+p.val))) := by
  obtain ⟨t⟩ := Z.through h P
  refine ⟨t.z,t.one,fun A ↦ ?_⟩
  obtain ⟨r,hr⟩ := E.image _ _ (t.finite
    (fun X i j ↦ (P.basis f).coord i ((T.obj f).d (D.gen X) (P.basis f j))) (P.degree f) A)
  exact ⟨_,t.corner A r hr⟩

include Z H E K in
/-- This transfer allows arbitrary modules with the exact source
character, with no category O hypothesis on them. -/
theorem corner (h : T.Isolates c lam q p f)
    {U : J → Fibre D.U} (P : Products T U) (M : Fibre D.U) (hm : Over (c.χ (lam+q.val)) M.ann) :
    Nonempty (Corner (P.action f) M (c.χ (lam+p.val))) := by
  obtain ⟨t⟩ := Z.verma_corner h P
  exact t.transfer (K.kernel _ _ hm)

end Standards
end BMSZ.Counting.Continuation.AV
