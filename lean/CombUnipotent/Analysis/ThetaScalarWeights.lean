import CombUnipotent.Analysis.ThetaScalarGrades

/-!
# Vacuum weights and untwisted compact invariants

The action on the polynomial variables uses inverse matrices. The
scalar multiplying a polynomial is the actual compact vacuum character.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.VacuumCriterion
open Moment.Fock MeasureTheory Module BMSZ.Howe MvPolynomial

variable {ι J V : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι]
  {K : Type*} [Group K] {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  {r : K →* (E →L[ℂ] E)} {χ : K →* ℂ} {φ : Pol ι →ₗ[ℂ] E}
  {A : K → End ℂ V} {b : (ι → ℂ) →ₗ[ℂ] V}

/-- The action on polynomial vectors in polarized coordinates. -/
def Pulls (A : K → End ℂ V) (b : (ι → ℂ) →ₗ[ℂ] V)
    (r : K →* (E →L[ℂ] E)) (χ : K →* ℂ) (φ : Pol ι →ₗ[ℂ] E) : Prop :=
  ∀ k, ∃ t : End ℂ (ι → ℂ), ∃ u : Pol ι → Pol ι,
    (∀ z, b (t z) = A k (b z)) ∧
    (∀ (z : ι → ℂ) p, eval z (u p) = χ k * eval (t z) p) ∧
    ∀ p, φ (u p) = r k (φ p)

theorem Pulls.grade (h : Pulls A b r χ φ) (k : K) (d : ℕ) (p : Slot ι d) :
    ∃ z ∈ Slot ι d, φ z = r k (φ p.val) := by
  obtain ⟨_,u,_,hu,he⟩ := h k
  exact ⟨u p.val,degree_of_pull hu d p,he _⟩

omit [Fintype ι] in
theorem Pulls.fixed (h : Pulls A b r χ φ) (hi : Function.Injective φ)
    (hb : Function.Injective b) {p : Pol ι} (hp : ∀ k, r k (φ p) = χ k • φ p)
    (k : K) (x y : ι → ℂ) (hxy : b y = A k (b x)) : eval y p = eval x p := by
  obtain ⟨t,u,ht,hu,he⟩ := h k
  have e : u p = χ k • p := hi (by rw [he,hp,map_smul])
  have hc : χ k ≠ 0 := by
    intro hz
    have hm := map_mul χ k k⁻¹
    rw [mul_inv_cancel,map_one,hz,zero_mul] at hm
    exact one_ne_zero hm
  have hx := hu x p
  rw [e,← C_mul',map_mul,eval_C,hb ((ht x).trans hxy.symm)] at hx
  exact mul_left_cancel₀ hc hx.symm

section Compact

variable {F : Type*} [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [PolynormableSpace ℂ F] [FirstCountableTopology F] [CompleteSpace F] [T2Space F]
  [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K]
  [MeasurableSpace K] [BorelSpace K] (dk : Measure K) [IsFiniteMeasure dk]
  [dk.IsMulRightInvariant] [NeZero dk] {ρ : K →* (F →L[ℂ] F)} {ψ : Pol ι →ₗ[ℂ] F}
  {q : J → Pol ι} {G : Set (End ℂ V)}

include dk in
theorem Pulls.exhaust (h : Pulls A b ρ χ ψ)
    (hc : Continuous χ) (hr : ∀ x, Continuous fun k ↦ ρ k x)
    (hi : Function.Injective ψ) (hd : DenseRange ψ)
    (hG : QuadraticInvariants G) (ho : G ⊆ Set.range A)
    {a : V →ₗ[ℂ] (ι → ℂ)} (hab : ∀ z, a (b z) = z)
    (he : ∀ g ∈ G, ∀ v, b (a (g v)) = g (b (a v)))
    (hq : ∀ j, IsHomogeneous (q j) 2)
    (hs : ∀ f ∈ invariant G 2, ∃ w ∈ symbols q, ∀ z, eval z w = f (b z))
    {U : Submodule ℂ F} (hu : IsClosed (U : Set F)) (hv : ψ 1 ∈ U)
    (hχ : ∀ k x, ρ k x - χ k • x ∈ U) (ht : Step q ψ U) : U = ⊤ := by
  refine grades dk hc hr hd h.grade hq ?_ hu hv hχ ht
  intro d p hp
  refine restrict_invariants hab hG hs p ?_
  intro g hg v
  obtain ⟨k,rfl⟩ := ho hg
  exact h.fixed hi (Function.LeftInverse.injective (g := a) hab) hp k _ _ (he _ hg v)

end Compact
end BMSZ.Analysis.SectionTen.InductionStep.VacuumCriterion
