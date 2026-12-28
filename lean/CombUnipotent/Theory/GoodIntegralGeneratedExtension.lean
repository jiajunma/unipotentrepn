import CombUnipotent.Theory.GoodIntegralGeneratedBasis

/-! # Lifting finite generators through an extension -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Generation
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Module MeasureTheory QuotientDual
open scoped Classical

variable {V X Y Z : Type*}
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
  [SeparatingDual ℂ X] [SeparatingDual ℂ Y] [SeparatingDual ℂ Z]
  {K D I : Type*} [Group K] [Group D] [Fintype I]
  [TopologicalSpace K] [MeasurableSpace K] [IsTopologicalGroup K] [BorelSpace K] [CompactSpace K]
  {dk : Measure K} [IsFiniteMeasure dk] [dk.IsMulRightInvariant]
  [dk.IsOpenPosMeasure] [dk.IsInvInvariant]
  {i : K →* D} {t : D →* (X →L[ℂ] X)} {u : D →* (Y →L[ℂ] Y)} {r : D →* (Z →L[ℂ] Z)}
  {P : Paths V D I} {F : Layers V X} {G : Layers V Z}

/-- The kernel condition is imposed only on compact finite vectors.
The maps may have a nonzero kernel at the first term. -/
theorem extension (hX : Layers.Good P i t F) (hZ : Layers.Good P i r G)
    (A : Moment.Differential P u)
    (hs : ∀ x, Continuous fun k ↦ t (i k)⁻¹ x)
    (ha : Accepts dk (fun k ↦ (i k)⁻¹) t {κ | Continuous κ})
    (hs' : ∀ y, Continuous fun k ↦ u (i k)⁻¹ y)
    (ha' : Accepts dk (fun k ↦ (i k)⁻¹) u {κ | Continuous κ})
    (j : X →L[ℂ] Y) (hj : ∀ g x, j (t g x) = u g (j x))
    (q : Y →L[ℂ] Z) (hq : Function.Surjective q)
    (he : ∀ g y, q (u g y) = r g (q y))
    (hf : ∀ y, q y = 0 → FiniteOrbit i u y → y ∈ Set.range j) :
    FiniteGeneration i u A.act := by
  obtain ⟨B,hB⟩ := hX.differential
  obtain ⟨C,hC⟩ := hZ.differential
  obtain ⟨s,hs₀,hs₁,hs₂⟩ := from_good hX
  obtain ⟨v,hv₀,hv₁,hv₂⟩ := from_good hZ
  choose p hp hp' using fun z : v ↦
    Residual.lift_vector hs' ha' he (hv₁ z z.prop) (hq z)
  let _ := hv₀.fintype
  refine ⟨j '' s ∪ Set.range p,(hs₀.image _).union (Set.finite_range p),?_,?_⟩
  · rintro _ (⟨x,hx,rfl⟩ | ⟨z,rfl⟩)
    · exact FiniteOrbit.map j hj (hs₁ x hx)
    exact hp z
  intro S hS ht hmem y hy
  have hx (x) (h : FiniteOrbit i t x) : j x ∈ S := by
    refine hs₂ (S.comap j.toLinearMap) ?_ (fun x h ↦ ht (Or.inl ⟨x,h,rfl⟩)) x h
    intro a w hw
    change j (F.act a w) ∈ S
    rw [← hB,B.intertwines_act j hj A]
    exact hS _ _ hw
  have hz : q y ∈ S.map q.toLinearMap := by
    refine hv₂ _ ?_ ?_ _ (FiniteOrbit.map q he hy)
    · rintro a _ ⟨w,hw,rfl⟩
      refine ⟨A.act a w,hS _ _ hw,?_⟩
      rw [← hC]
      exact A.intertwines_act q he C a w
    · intro z hz
      exact ⟨p ⟨z,hz⟩,ht (Or.inr (Set.mem_range_self _)),hp' ⟨z,hz⟩⟩
  obtain ⟨w,hw,hw'⟩ := hz
  have hy' := sub hy (hmem _ hw)
  have hk : q (y-w) = 0 := by rw [map_sub,sub_eq_zero]; exact hw'.symm
  obtain ⟨x,hx',he'⟩ := Residual.lift_vector hs ha hj hy' (hf _ hk hy')
  exact (S.sub_mem_iff_left hw).mp (he' ▸ hx x hx')

end BMSZ.Theory.GoodIntegral.Generation
