import CombUnipotent.Analysis.SphericalRootsSplit

/-! # Theorems 6.15 and 10.9 with spherical estimates from the common root coordinates -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity MeasureTheory CompletedTensor

variable {a s : Signature} {n z : ℕ} {μ : ℝ}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {N K M L : Subgroup G} [LocallyCompactSpace N] [CompactSpace K]
  {dg : Measure G} [dg.IsHaarMeasure] (C : Coordinates a N K M L n z)

namespace Coordinates

def profile := C.D.profile (R := a) (probability K) C.a a.chamber

def target [CompactSpace M] (hf : FullMeasure N L dg) :
    HC a.kind.alpha a.kind.beta (a.kind.nu a.dim) C.profile := by
  have := C.locallyCompact
  have := C.right dg
  exact C.hc (probability K) hf (Set.Subset.refl _)

include dg in
theorem identify (t : G → Coord a.rank)
    (ht : ∀ g, t g ∈ a.chamber ∧ ∃ k l : K, g = (k : G) * C.a (t g) * (l : G)) (g : G) :
    C.profile (t g) = C.D.sphericalFunction (probability K) g := by
  have := C.locallyCompact
  have := C.right dg
  exact C.D.profile_eq dg C.chart.db (probability K) t ht g

omit [CompactSpace K] in
theorem origin (t : G → Coord a.rank)
    (ht : ∀ g, t g ∈ a.chamber ∧ ∃ k l : K, g = (k : G) * C.a (t g) * (l : G)) :
    t 1 = 0 := by
  obtain ⟨_,k,l,h⟩ := ht 1
  have hk : C.a (t 1) * (l : G) = (1 : N) * (↑(k⁻¹ : K) : G) := by
    rw [Subgroup.coe_one,one_mul,Subgroup.coe_inv]
    rw [mul_assoc] at h
    exact (eq_inv_of_mul_eq_one_right h.symm)
  have he := congrArg C.D.β hk
  rw [Coordinates.a,axis,C.D.read_β,C.D.read_β] at he
  rw [← C.chart.H_axis (t 1),he,C.chart.H_one]

end Coordinates

namespace Radial

variable {C} [CompactSpace M] (Y : Radial C dg s μ)
  {E F U V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {A : G → Pairing E U} {B : G → Pairing F V}
  {p : Seminorm ℂ E} {r : Seminorm ℂ U}
  [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
  [IsTopologicalAddGroup U] [IsTopologicalAddGroup V]
  [Module ℝ F] [IsScalarTower ℝ ℂ F] [ContinuousSMul ℂ F]
  [Module ℝ V] [IsScalarTower ℝ ℂ V] [ContinuousSMul ℂ V]
  {J : E →L⋆[ℂ] U} {W : F →L⋆[ℂ] V}
  {O : Type*} [TopologicalSpace O] [CompactSpace O] {l : ℕ}
  {H : Type*} [Group H]
  {P Q : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace P] [CompleteSpace Q]
  {π : Action G P} {τ : Action G Q} {X Z : Type*}
  (R : SmoothFamily Y.data π τ X Z A B J W)
  (hJ : DenseRange J) (hW : DenseRange W)
  (hπ : ∀ z, Continuous fun g ↦ π g z) (hτ : ∀ z, Continuous fun g ↦ τ g z)
  (T : Target H B) (he : ∀ h y, W (T.act h y) = T.dual h (W y))
  (hp : Continuous p) (hr : Continuous r) (hA : CoeffBound A p r (Y.U ∘ Y.cartan.coord))
  (m : O → Analysis.Model l →ₗ[ℝ] Analysis.Model l)
  (hm : Continuous fun z : Analysis.Model l × O ↦ m z.2 z.1)
  (i : F →L[ℝ] Analysis.Model l) (j : V →L[ℝ] Analysis.Model l)

include R hJ hW hπ hτ he hp hr hA hm

theorem theorem_6_15 (hB : ∀ g y v, InModel m (i y) (j v) a.kind.mult a.dim s.dim
    (Y.cartan.coord g) (0 : Coord 0) (B g y v)) :
    ∃ p' q' c, ∃ I : MatrixIntegral dg A B p' q' c, 0 < c ∧
      (realize I.form (conjMap J W)).ker = I.form.ker ∧
      ∃ H₀ : Form (CompletedTensor E F ⧸ I.form.ker),
        UnitaryForm (fun h ↦ T.onQuotient I h) H₀ ∧
        ∀ x y, H₀ (I.form.ker.mkQ x) (I.form.ker.mkQ y) = I.form y (conjMap J W x) := by
  have := C.locallyCompact
  have := C.inv dg
  exact theorem_6_15_smooth Y.dual R hJ hW C.D C.chart.db (probability K)
    Y.identification (C.edge dg) hπ hτ T he hp hr hA m hm i j hB
    (R.measurable_of_model hJ hW hp hr hA m hm i j hB)

variable [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {N' K' M' L' : Subgroup H} [LocallyCompactSpace N'] [CompactSpace K'] [CompactSpace M']
  {n' z' : ℕ} {dh : Measure H} [dh.IsHaarMeasure]

/-- The positive quotient and its actual target profile. -/
theorem theorem_10_9 (step : GrowthStep s a μ) (D : Coordinates s N' K' M' L' n' z')
    (full : Coordinates.FullMeasure N' L' dh) (t : H → Coord s.rank)
    (ht : ∀ g, t g ∈ s.chamber ∧ ∃ k l : K', g = (k : H) * D.a (t g) * (l : H))
    (hB : ∀ h g y v, InModel m (i y) (j v) a.kind.mult s.dim a.dim (t h) (Y.cartan.coord g)
      (B g (T.act h y) v)) :
    ∃ p' q' c, ∃ I : MatrixIntegral dg A B p' q' c, 0 < c ∧
      (realize I.form (conjMap J W)).ker = I.form.ker ∧
      ∃ H₀ : Form (CompletedTensor E F ⧸ I.form.ker),
        UnitaryForm (fun h ↦ T.onQuotient I h) H₀ ∧
        (∀ x y, H₀ (I.form.ker.mkQ x) (I.form.ker.mkQ y) = I.form y (conjMap J W x)) ∧
        ∃ d : ReducedBound I.form (T.onTensor E) t s.kind.mult (a.dim - s.kind.nu s.dim)
          D.profile, ∀ h z, d.act h z = T.onQuotient I h z := by
  have := C.locallyCompact
  have := C.inv dg
  have ht₀ := D.origin t ht
  refine step.geometric_10_9_smooth (D.target full) t ht₀ R hJ hW C.D C.chart.db
    (probability K) Y.identification (C.edge dg) hπ hτ T he hp hr hA m hm i j hB ?_
  refine R.measurable_of_model hJ hW hp hr hA m hm i j ?_
  intro g y v
  obtain ⟨w,ζ,k,k',hw,hζ,hω⟩ := hB 1 g y v
  rw [ht₀,GrowthStep.weight_zero] at hw
  rw [map_one] at hω
  exact ⟨w,ζ,k,k',hw,hζ,hω⟩

end Radial
end BMSZ.Analysis.Positive.ClassicalRoots
