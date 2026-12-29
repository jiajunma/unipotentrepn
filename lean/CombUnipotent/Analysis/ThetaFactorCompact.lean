import CombUnipotent.Analysis.ThetaFactor

/-!
# Compact admissibility and infinitesimal action on algebraic subquotients

All compact orbits in the upper space are finite-dimensional. The lower
space may be nonclosed. The quotient carries the induced action and
finite compact multiplicities without choosing any topology on it.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.HarishChandra

open Module LinearMap MeasureTheory QuotientDual StarExact StarExact.Decay

variable {K G X E V : Type} [Group K] [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup E] [Module ℂ E]
  {N M : Submodule ℂ E}

theorem finite_hom_orbit [FiniteDimensional ℂ V] (s : K →* Module.End ℂ V)
    {r : K →* Module.End ℂ X} (h : ∀ x, FiniteDimensional ℂ (orbit r x))
    (f : V →ₗ[ℂ] X) : FiniteDimensional ℂ (orbit (homAction s r) f) := by
  let e := finBasis ℂ V
  let S := ⨆ i, orbit r (f (e i))
  have hs : S.FG := Submodule.fg_iSup (fun i ↦ orbit r (f (e i))) (fun i ↦ Module.Finite.iff_fg.mp (h _))
  have := Module.Finite.of_fg hs
  have := maps_finite (V := V) S
  apply Submodule.finiteDimensional_of_le (S₂ := maps V S)
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  apply mem_maps.mpr
  intro v
  rw [homAction_apply,← e.sum_repr (s k⁻¹ v),map_sum,map_sum]
  apply S.sum_mem
  intro j _
  rw [map_smul,map_smul]
  exact S.smul_mem _ ((le_iSup (fun i ↦ orbit r (f (e i))) j) (mem_orbit r k _))

namespace Factor

variable (F : Factor N M X) [TopologicalSpace E] [IsTopologicalAddGroup E]
  {i : K →* G} {π : G →* (E →L[ℂ] E)}
  (h : ∀ k, Respects N M (action i π k)) (hm : M ≤ finiteSpace i π)

include hm

theorem orbit_finite (x : X) : FiniteDimensional ℂ (orbit (F.induced _ h) x) := by
  let W := orbit (action i π) (F.j x)
  have : FiniteDimensional ℂ W := hm (F.section_mem x)
  apply Submodule.finiteDimensional_of_le (S₂ := W.map F.q)
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  exact ⟨_,mem_orbit _ k _,rfl⟩

variable [TopologicalSpace K] [SeparatingDual ℂ E]

theorem continuous (hc : ∀ x, Continuous fun k ↦ π (i k) x) :
    weakContinuous (F.induced _ h) := by
  intro x L
  let W := orbit (action i π) (F.j x)
  have : FiniteDimensional ℂ W := hm (F.section_mem x)
  obtain ⟨P,hp⟩ := continuous_test W (L.comp F.q)
  have he : (fun k ↦ L (F.induced _ h k x)) = fun k ↦ P (π (i k) (F.j x)) :=
    funext fun k ↦ (hp _ (mem_orbit _ k _)).symm
  rw [he]
  exact P.continuous.comp (hc _)

omit [TopologicalSpace K] in
theorem velocity_of_test {p : ℝ → K} {T : Module.End ℂ E}
    (hd : ∀ y (P : E →L[ℂ] ℂ), HasDerivAt (fun t ↦ P (π (i (p t)) y)) (P (T y)) 0) :
    velocity (F.induced _ h) p (F.op T) := by
  intro x L
  let W := orbit (action i π) (F.j x)
  have : FiniteDimensional ℂ W := hm (F.section_mem x)
  let S := W ⊔ Submodule.span ℂ {T (F.j x)}
  have : FiniteDimensional ℂ S := by unfold S; infer_instance
  obtain ⟨P,hp⟩ := continuous_test S (L.comp F.q)
  have he (k : K) : P (π (i k) (F.j x)) = L (F.induced _ h k x) :=
    hp _ (Submodule.mem_sup_left (mem_orbit _ k _))
  have hx : P (T (F.j x)) = L (F.op T x) :=
    hp _ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
  simpa only [he,hx] using hd (F.j x) P

variable [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]
  [PolynormableSpace ℂ E] [T2Space E] {dk : Measure K} [IsFiniteMeasure dk]
  [dk.IsOpenPosMeasure] [dk.IsInvInvariant]

theorem finite_types (ha : Admissible dk i π)
    (hc : ∀ x, Continuous fun k ↦ π (i k) x) : FiniteTypes (F.induced _ h) := by
  intro W _ _ _ τ
  obtain ⟨κ,hκ,hf,he⟩ := type_kernel dk τ
  obtain ⟨S,hs,hS⟩ := algebraic_average ha hκ hf
  refine ⟨S.map F.q,inferInstance,?_⟩
  intro f h' w
  obtain ⟨y,hy,_,hy'⟩ := hS (F.j (f w)) (hm (F.section_mem _))
  refine ⟨y,hy,?_⟩
  suffices F.q y - f w ∈ (⊥ : Submodule ℂ X) by simpa [sub_eq_zero] using this
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro L _
  have h₁ := he (L.comp f) w (by
    simp only [LinearMap.comp_apply,h']
    exact F.continuous h hm hc _ _)
  simp only [LinearMap.comp_apply,h'] at h₁
  rw [map_sub,sub_eq_zero,h₁]
  exact hy' (L.comp F.q)

end Factor
end BMSZ.Analysis.SectionTen.HarishChandra
