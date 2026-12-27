import CombUnipotent.Analysis.StarGenerationRanks
import CombUnipotent.Analysis.StarCompactSubspace
import CombUnipotent.Analysis.IntegralGradedAverages

/-! # Invariance of the weak cycle under a change of completion -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open Module BMSZ.Orbit BMSZ.Orbit.SYD Moment StarExact QuotientDual
open scoped Classical

universe u

variable {V K D I : Type*} [AddCommGroup V] [Module ℂ V]
  [Group K] [Group D] [Fintype I] {P : Paths V D I} {i : K →* D}
  {X Y : Type u} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  {t : D → X →L[ℂ] X} {r : D →* Y →L[ℂ] Y}
  {xs : DualPart} {O : OrbitRanks V xs} {A : WeakAC.{u} D}
  {p : X →L[ℂ] Y}

omit [IsTopologicalAddGroup Y] in
theorem finiteOrbit_reflect {r : D → Y →L[ℂ] Y} (hp : Function.Injective p)
    (he : ∀ g x, p (t g x) = r g (p x)) {x} (h : FiniteOrbit i r (p x)) :
    FiniteOrbit i t x := by
  let M := Submodule.span ℂ (Set.range fun k ↦ t (i k) x)
  let N := Submodule.span ℂ (Set.range fun k ↦ r (i k) (p x))
  have : FiniteDimensional ℂ N := h
  have hmn : M ≤ N.comap p.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    change p (t (i k) x) ∈ N
    rw [he]
    exact Submodule.subset_span (Set.mem_range_self k)
  exact FiniteDimensional.of_injective
    ((p.toLinearMap.comp M.subtype).codRestrict N (fun z ↦ hmn z.prop))
    (fun _ _ h ↦ Subtype.ext (hp (congrArg Subtype.val h)))

/-- The two realizations need only agree on the compact finite vectors.
The differential on the target can be supplied independently. -/
theorem WeakAC.Graded.transfer (ha : A.Graded P i O) [SeparatingDual ℂ Y]
    {a} (hx : A.has t a) {F} (hf : Layers.Good P i t F)
    (b : Differential P r) (hp : Function.Injective p)
    (he : ∀ g x, p (t g x) = r g (p x))
    (hfin : ∀ y, FiniteOrbit i r y → y ∈ Set.range p) : A.has r a := by
  obtain ⟨d,hd⟩ := hf.differential
  have hb (c x) : p.toLinearMap (F.act c x) = b.act c (p.toLinearMap x) := by
    rw [← hd]
    exact d.intertwines_act p he b c x
  have := hf.good
  have hg : Layers.Good P i r (F.image _ _ hb) := by
    refine ⟨fun y ↦ by rw [map_one]; rfl,fun g l y ↦ by rw [map_mul]; rfl,
      ⟨b,rfl⟩,?_,?_,?_,F.image_finite _ _ hb⟩
    · rintro n k _ ⟨x,hx,rfl⟩
      exact ⟨_,hf.stable n k x hx,he _ _⟩
    · intro n
      have := hf.finite n
      change FiniteDimensional ℂ ((F.space n).map p.toLinearMap)
      infer_instance
    · intro y hy
      obtain ⟨x,rfl⟩ := hfin y hy
      obtain ⟨n,hn⟩ := hf.exhaustive x (finiteOrbit_reflect hp he hy)
      exact ⟨n,x,hn,rfl⟩
  apply (ha hg).mpr
  exact OrbitRanks.reads_transport (LinearEquiv.ofBijective (F.maps _ _ hb).induced
    ⟨Layers.injective_image hb hp,F.onto_image _ _ hb⟩) ((ha hf).mp hx)

variable [PolynormableSpace ℂ Y] (B : Differential P r)
  {S : Submodule ℂ Y} (hc : IsClosed (S : Set Y)) (hs : ∀ g y, y ∈ S → r g y ∈ S)

omit [Fintype I] in
include hc hs in
theorem Moment.Differential.stable (j : I) (y : Y) (hy : y ∈ S) : B.atLine j y ∈ S := by
  have := separating_quotient hc
  apply (Submodule.Quotient.mk_eq_zero S).mp
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  have he (u : ℝ) : (L.comp S.mkQL) (r (P.line j u) y) = 0 := by
    have hv : S.mkQL (r (P.line j u) y) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (hs _ _ hy)
    exact (congrArg L hv).trans (map_zero L)
  have hd := B.deriv j y (L.comp S.mkQL)
  simp only [he] at hd
  rw [map_zero]
  exact hd.unique (hasDerivAt_const _ _)

def Moment.Differential.subspace (hc : IsClosed (S : Set Y)) (hs : ∀ g y, y ∈ S → r g y ∈ S) :
    Differential P (restricted r S hs) where
  atLine j := (B.atLine j).restrict (B.stable hc hs j)
  deriv j y L := by
    obtain ⟨f,hf⟩ := StrongDual.exists_extension S L
    have he (u : ℝ) : f (r (P.line j u) y.val) =
        L (restricted r S hs (P.line j u) y) :=
      hf (restricted r S hs (P.line j u) y)
    have he' : f (B.atLine j y.val) = L (((B.atLine j).restrict (B.stable hc hs j)) y) :=
      hf (((B.atLine j).restrict (B.stable hc hs j)) y)
    simpa only [he,he'] using B.deriv j y.val f

end BMSZ.Analysis.SectionTen
