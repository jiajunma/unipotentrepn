import CombUnipotent.Howe.TraceMinimum

/-!
# Contracting all common real characteristic covectors

The inverse in the coadjoint action is explicit. A single cover
element makes every coordinate small at once.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.Polar.Lie Analysis.RootDensity ClassicalSpace
open LinearMap Metric NormedSpace
open scoped Classical Matrix.Norms.Operator RealInnerProductSpace

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature}
  {G : Type} [Group G] [TopologicalSpace G] (M : C.MatrixModel G)
open Analysis.SectionTen.InductionStep

variable {ι : Type} [Fintype ι] (R) (a : Module.Basis ι ℝ (real C))

def coaxis (g : G) (ξ : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, ξ j * a.repr (adjointOp M g⁻¹ (a i)) j

theorem raised_pair (ξ : ι → ℝ) (X : real C) :
    tracePair R (raised R a ξ) X = ∑ j, ξ j * a.repr X j := by
  change traceForm C R _ _ = _
  rw [raised,map_sum,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
  exact congrArg (ξ i * ·) (dual_apply R a i X)

theorem coaxis_pair (g : G) (ξ : ι → ℝ) (i : ι) :
    coaxis M a g ξ i = tracePair R (adjointOp M g (raised R a ξ)) (a i) := by
  rw [tracePair_symm,trace_adjoint,raised_pair]
  rfl

variable {S : ClassicalGroup} (b : Module.Basis ι ℝ (real S.space))

def coaction (g : S.G) (ξ : ι → ℝ) : ι → ℝ :=
  coaxis S.matrix b (S.native.cover.proj g) ξ

theorem contract_covector {ξ : ι → ℝ} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ m : ℕ, 0 < m → m ≤ Module.finrank ℂ S.V → symbol S.sig b ξ c m = 0) :
    (0 : ι → ℝ) ∈ closure (Set.range fun g : S.G ↦ coaction b g ξ) := by
  let F : real S.space →ₗ[ℝ] ι → ℝ :=
    LinearMap.pi fun i ↦ (traceForm S.space S.sig).flip (b i)
  have hnil := (common_zeros S.sig b ξ hc).mp h
  refine closure_mono ?_ (contract_nilpotent S.matrix S.sig hnil F)
  rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
  obtain ⟨g,hg⟩ := S.native.cover.onto u
  refine ⟨g,funext fun i ↦ ?_⟩
  change coaxis S.matrix b (S.native.cover.proj g) ξ i =
    tracePair S.sig (adjointOp S.matrix u (raised S.sig b ξ)) (b i)
  rw [hg,coaxis_pair S.sig]

theorem contract_small {ξ : ι → ℝ} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ m : ℕ, 0 < m → m ≤ Module.finrank ℂ S.V → symbol S.sig b ξ c m = 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ g : S.G, ‖coaction b g ξ‖ < ε := by
  obtain ⟨_,⟨g,rfl⟩,hg⟩ := Metric.mem_closure_iff.mp (contract_covector b hc h) ε hε
  exact ⟨g,by simpa using hg⟩

end BMSZ.Howe.Scale
