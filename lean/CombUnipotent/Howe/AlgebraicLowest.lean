import CombUnipotent.Howe.AlgebraicInverse

/-!
# Simultaneous compact complements and cyclicity

The product action on a finite grade is averaged once, so that the
same complement works for both compact groups. On the complement the
projection onto a cyclic subspace is averaged for one action alone.
-/

noncomputable section
namespace BMSZ.AC.Orbits
open Module MeasureTheory Analysis.SectionTen.Moment.Fock Howe

variable {K H X : Type} [Group K] [Group H] [AddCommGroup X] [Module ℂ X]
  [TopologicalSpace X] [IsTopologicalAddGroup X] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
  {π : K →* (X →L[ℂ] X)} {σ : H →* (X →L[ℂ] X)}
  {A B D : Submodule ℂ X}

variable [FiniteDimensional ℂ D] (hc : Tested π)

include hc in
theorem lowest (d : InvariantUnder π D) (z : InvariantUnder π A) :
    ∃ J : Lowest D A, InvariantUnder π J.space := by
  let C := A.comap D.subtype
  obtain ⟨q,hq,hm,he⟩ := retract hc d C (fun k _ h ↦ z k _ h)
  let p := D.subtype - D.subtype.comp q
  have hi : LinearMap.range p ≤ D := by
    rintro _ ⟨x,rfl⟩
    exact D.sub_mem x.prop (q x).prop
  refine ⟨⟨LinearMap.range p,hi,?_,p.rangeRestrict,?_⟩,?_⟩
  · rintro _ ⟨x,rfl⟩ hx
    have hy : x.val ∈ A := (sub_add_cancel x.val (q x).val) ▸ A.add_mem hx (hm x)
    exact sub_eq_zero.mpr (congrArg Subtype.val (he x hy)).symm
  · intro x
    change x.val - (x.val - (q x).val) ∈ A
    rw [sub_sub_cancel]
    exact hm x
  rintro k _ ⟨x,rfl⟩
  refine ⟨d.act k x,?_⟩
  change π k x - (q (d.act k x)).val = π k (x.val - (q x).val)
  rw [map_sub,hq]
  rfl

include hc in
theorem cyclic (h : InvariantUnder σ D) (j : InvariantUnder π D) (hcmt : h.Commuting j)
    (w : InvariantUnder π B) (v : D) (hv : v.val ∈ B) : h.Generates v D B := by
  obtain ⟨p,hp,hm,he⟩ := retract hc j (B.comap D.subtype) (fun k _ hx ↦ w k _ hx)
  intro f hf hF
  let g := f.codRestrict D hF
  have hg : g v = p (g v) := by
    have e := hcmt g p (hf.endo hF) hp v
    rwa [he v hv] at e
  exact show g v ∈ B.comap D.subtype from hg.symm ▸ hm _

variable [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]

def together (h : ∀ k l x, σ l (π k x) = π k (σ l x)) :
    K × H →* (X →L[ℂ] X) where
  toFun g := (π g.1).comp (σ g.2)
  map_one' := by
    ext x
    simp only [Prod.fst_one,Prod.snd_one,map_one,ContinuousLinearMap.comp_apply]
    rfl
  map_mul' g t := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [Prod.fst_mul,Prod.snd_mul,map_mul,ContinuousLinearMap.comp_apply,
      mul_apply_eq_comp,ContinuousLinearMap.comp_apply,h]

variable (hs : Tested σ) (h : ∀ k l x, σ l (π k x) = π k (σ l x))

include hc hs in
theorem jointly_tested : Tested (together h) := by
  intro x
  obtain ⟨ι,_,v,c,hc',he⟩ := hs x
  choose α hα w b hb hb' using fun i ↦ hc (v i)
  letI := hα
  refine ⟨Σ i, α i,inferInstance,fun ij ↦ w ij.1 ij.2,
    fun ij g ↦ c ij.1 g.2 * b ij.1 ij.2 g.1,
    fun ij ↦ ((hc' ij.1).comp continuous_snd).mul ((hb _ _).comp continuous_fst),?_⟩
  intro g
  change π g.1 (σ g.2 x) = _
  simp only [he,map_sum,map_smul,hb',Finset.smul_sum,smul_smul,Fintype.sum_sigma]

include hc hs h in
theorem joint_lowest (d : InvariantUnder π D) (d' : InvariantUnder σ D)
    (z : InvariantUnder π A) (z' : InvariantUnder σ A) :
    ∃ J : Lowest D A, InvariantUnder π J.space ∧ InvariantUnder σ J.space := by
  obtain ⟨J,hj⟩ := lowest (jointly_tested hc hs h) (D := D) (A := A)
    (fun g x hx ↦ d g.1 _ (d' g.2 x hx)) (fun g x hx ↦ z g.1 _ (z' g.2 x hx))
  refine ⟨J,fun k x hx ↦ ?_,fun l x hx ↦ ?_⟩
  · have ht : π k (σ 1 x) ∈ J.space := hj (k,1) _ hx
    rw [map_one] at ht
    exact ht
  have ht : π 1 (σ l x) ∈ J.space := hj (1,l) _ hx
  rw [map_one] at ht
  exact ht

end BMSZ.AC.Orbits
