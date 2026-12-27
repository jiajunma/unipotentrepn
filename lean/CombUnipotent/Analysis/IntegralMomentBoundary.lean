import CombUnipotent.Analysis.IntegralMomentSupport

/-! # The boundary assertion in the proof of Lemma 10.6 -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit
open scoped Classical TensorProduct

namespace Moment
open LinearMap Module

variable {V W U : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
variable {Φ C M : Type*}
  [AddCommGroup C] [Module ℂ C] [Module (Poly V) C]
  [AddCommGroup M] [Module ℂ M] [Module (Poly V) M]
  {a : Φ → V →ₗ[ℂ] W} {b : Φ → W →ₗ[ℂ] V}
  {e : C →ₗ[ℂ] (Φ → ℂ)} {p : C ⊗[ℂ] U →ₗ[ℂ] M}

/-- All polynomial equations of the determinantal variety of rank
at most r act by zero. -/
def CutOff (V : Type*) [AddCommGroup V] [Module ℂ V] (r : ℕ)
    (M : Type*) [AddCommGroup M] [Module (Poly V) M] : Prop :=
  ∀ F : Poly V, (∀ x : Module.End ℂ V, finrank ℂ x.range ≤ r → ev x F = 0) →
    F ∈ Module.annihilator (Poly V) M

theorem Graded.cutOff [FiniteDimensional ℂ W] (g : Graded a b e p) {r : ℕ}
    (h : finrank ℂ W ≤ r) : CutOff V r M := by
  intro F hF
  exact g.zero _ fun t ↦ hF _ ((rank_through (a t) (b t)).trans h)

variable {r : ℕ} {N : Type*} [AddCommGroup N] [Module (Poly V) N]

omit [Module ℂ M] in
theorem CutOff.quotient (h : CutOff V r M) (q : M →ₗ[Poly V] N)
    (hq : Function.Surjective q) : CutOff V r N := by
  intro F hF
  apply Module.mem_annihilator.mpr
  intro y
  obtain ⟨m,rfl⟩ := hq y
  rw [← map_smul,Module.mem_annihilator.mp (h F hF) m,map_zero]

theorem CutOff.sum {I : Type*} {M : I → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module (Poly V) (M i)]
    (h : ∀ i, CutOff V r (M i)) : CutOff V r (∀ i, M i) := by
  intro F hF
  exact Module.mem_annihilator.mpr fun m ↦ funext fun i ↦
    Module.mem_annihilator.mp (h i F hF) (m i)

theorem CutOff.rank [FiniteDimensional ℂ V] (h : CutOff V r N)
    {x : Module.End ℂ V} (hx : point x ∈ Module.support (Poly V) N) :
    finrank ℂ x.range ≤ r := by
  by_contra! hlt
  obtain ⟨F,hF,he⟩ := separate x
  exact outside x F (h _ fun _ hy ↦ he _ (hy.trans_lt hlt)) hF hx

/-- Any graded quotient of the sum over the smaller signatures misses
every point of the final orbit. The proof works for an empty sum too. -/
theorem boundary [FiniteDimensional ℂ V] {I : Type*} {M : I → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module (Poly V) (M i)]
    {s : Kind} {xs : DualPart} {n : ℕ}
    (h : Good s xs n) (hs : quaternionic s) (hp : Partition (orthogonal s) xs)
    (hn : 2 ≤ xs.sum) (hm : ∀ i, CutOff V (xs.sum - 2) (M i))
    (q : (∀ i, M i) →ₗ[Poly V] N) (hq : Function.Surjective q)
    (x : Module.End ℂ V) (hx : HasColumns x (doubledOrbit s xs n)) :
    point x ∉ Module.support (Poly V) N := by
  intro hmem
  have he := ((CutOff.sum hm).quotient q hq).rank hmem
  rw [doubled_rank h hs hp hx] at he
  omega

end Moment

end BMSZ.Analysis.SectionTen
