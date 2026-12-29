import CombUnipotent.Howe.AlgebraicCoefficient

/-!
# Simultaneous weighted averages in two algebraic modules

The second family can act in either order. In the source transport
it is indexed by inverse elements, so no multiplication law for that
family is imposed here.
-/

noncomputable section
namespace BMSZ.AC.Orbits
open Module MeasureTheory Analysis.SectionTen.HarishChandra Analysis.SectionTen.Moment.Fock

variable {K X Y : Type} [Group K] [AddCommGroup X] [Module ℂ X] [AddCommGroup Y]
  [Module ℂ Y] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

def LocallyFinite (r : K → End ℂ X) : Prop :=
  ∀ x, FiniteMap fun k ↦ r k x

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
theorem local_of_orbit {π : K →* End ℂ X} (hc : weakContinuous π)
    (h : ∀ x, FiniteDimensional ℂ (orbit π x)) : LocallyFinite π := by
  intro x
  have := h x
  exact FiniteMap.of_finite (orbit π x) (fun k ↦ mem_orbit π k x) (hc x)

variable {r : K → End ℂ X} {s : K → End ℂ Y} {f : K → ℂ}

omit [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
theorem LocallyFinite.inverse (hr : LocallyFinite r) :
    LocallyFinite (fun k ↦ r k⁻¹) := by
  intro x
  obtain ⟨ι,_,v,c,hc,he⟩ := hr x
  exact ⟨ι,inferInstance,v,fun i k ↦ c i k⁻¹,fun i ↦ (hc i).comp continuous_inv,fun k ↦ he k⁻¹⟩

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
theorem LocallyFinite.weight (hr : LocallyFinite r) (hf : Continuous f) :
    LocallyFinite (fun k ↦ f k • r k) := by
  intro x
  obtain ⟨ι,_,v,c,hc,he⟩ := hr x
  refine ⟨ι,inferInstance,v,fun i k ↦ f k * c i k,fun i ↦ hf.mul (hc i),?_⟩
  intro k
  change f k • r k x = _
  simp only [he,Finset.smul_sum,smul_smul]

variable (dk : Measure K) [IsProbabilityMeasure dk] (hr : LocallyFinite r)
  (hf : Continuous f)

def weighted : End ℂ X := mean dk (τ := fun k ↦ f k • r k) (hr.weight hf)

theorem weighted_formula (x : X) (D : Dual ℂ X) :
    D (weighted dk hr hf x) = ∫ k, f k * D (r k x) ∂dk := by
  refine (mean_formula dk (τ := fun k ↦ f k • r k) (hr.weight hf) x D).trans ?_
  simp only [LinearMap.smul_apply,map_smul,smul_eq_mul]

theorem weighted_pair (hs : LocallyFinite s) (x : X) (y : Y) :
    (weighted dk hr hf x,weighted dk hs hf y) ∈
      Submodule.span ℂ (Set.range fun k ↦ (r k x,s k y)) := by
  let W := Submodule.span ℂ (Set.range fun k ↦ (r k x,s k y))
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).mp
  intro D hD
  let a := D.comp (LinearMap.inl ℂ X Y)
  let b := D.comp (LinearMap.inr ℂ X Y)
  have he (u : X) (v : Y) : D (u,v) = a u + b v := by
    change D (u,v) = D (u,0) + D (0,v)
    rw [← map_add]
    simp
  have h (k : K) : a (r k x) = -b (s k y) :=
    eq_neg_of_add_eq_zero_left ((he _ _).symm.trans
      ((W.mem_dualAnnihilator D).mp hD _ (Submodule.subset_span (Set.mem_range_self k))))
  rw [he,weighted_formula,weighted_formula]
  simp_rw [h,mul_neg,integral_neg,neg_add_cancel]

end BMSZ.AC.Orbits
