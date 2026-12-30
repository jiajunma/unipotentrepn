import CombUnipotent.AC.PairedQuotient

/-! # From a lower Weyl representative to an ordinary PBW kernel element -/

noncomputable section

namespace BMSZ.AC.IdealTransfer
open Module Howe
open scoped Classical

variable {E D : Type} [AddCommGroup E] [Module ℂ E] [Ring D] [Algebra ℂ D]
  {B : LinearMap.BilinForm ℂ E} (a : CCR B D)
  {G : Set (Module.End ℂ E)}
  {T U : Type} [AddCommGroup T] [Module ℂ T] [Ring U] [Algebra ℂ U]
  (p : D →ₗ[ℂ] T) (μ : U →ₐ[ℂ] D) (V : Submodule ℂ U)

/-- The preimage formulation only needs stability of the linear kernel
of the quotient projection under the changes of Weyl generators. -/
def StableKernel (G : Set (Module.End ℂ E)) (p : D →ₗ[ℂ] T) : Prop :=
  ∀ g ∈ G, ∀ f : D →ₐ[ℂ] D, (∀ y, f (a.gen y) = a.gen (g y)) →
    ∀ x, p x = 0 → p (f x) = 0

theorem fixed_of_equal (hs : StableKernel a G p) {x y : D} (hx : x ∈ a.fixed G)
    (e : p y = p x) : FixedClass a G p y := by
  intro g hg f hf
  have h := hs g hg f hf (y-x) (by rw [map_sub,e,sub_self])
  rw [map_sub,hx g hg f hf,map_sub,sub_eq_zero] at h
  exact h.trans e.symm

variable [FiniteDimensional ℂ E] [Nontrivial D]
  (hB : B.Nondegenerate) (full : a.algebra = ⊤)
  (hg : ∀ g ∈ G, ∀ x y, B (g x) (g y) = B x y)
  (q : QuadraticInvariants G)
  (h1 : 1 ≤ V.map μ.toLinearMap) (hv : V.map μ.toLinearMap ≤ a.piece 2)
  (hf : V.map μ.toLinearMap ≤ (a.fixed G).toSubmodule)
  (hd : invariant G 2 ≤ (V.map μ.toLinearMap).map (a.symbol 2))
  (av : ∀ n x, x ∈ a.piece n → FixedClass a G p x →
    ∃ y ∈ a.piece n, y ∈ a.fixed G ∧ p y = p x)
  (hs : StableKernel a G p)

include hB full hg q h1 hv hf hd av hs in
/-- If the class of a word has a representative of strictly smaller
Weyl degree, subtract the lift in the previous PBW piece. -/
theorem leading_kernel (hv1 : 1 ≤ V) (i : ℕ) (u : U) (hu : u ∈ V^(i+1))
    {y : D} (hy : y ∈ a.piece (2*i+1)) (e : p y = p (μ u)) :
    ∃ v ∈ V^(i+1), p (μ v) = 0 ∧ u-v ∈ V^i := by
  have hx : μ u ∈ a.fixed G := by
    apply word_fixed a _ hf (i+1)
    rw [← Submodule.map_pow V μ]
    exact ⟨u,hu,rfl⟩
  have h : p (μ u) ∈ invariantPiece a G p (2*i+1) := ⟨y,hy,fixed_of_equal a p hs hx e,e⟩
  rw [(paired_lift a p μ V hB full hg q h1 hv hf hd av i).2] at h
  obtain ⟨w,hw,ew⟩ := h
  change p (μ w) = p (μ u) at ew
  refine ⟨u-w,?_,by rw [map_sub,map_sub,ew,sub_self],by rwa [sub_sub_cancel]⟩
  exact Submodule.sub_mem _ hu (pow_le_pow_right₀ hv1 (Nat.le_succ i) hw)

theorem leading_kernel_zero (u : U) (hu : u ∈ V^0) (e : p (μ u) = 0) :
    ∃ v ∈ V^0, p (μ v) = 0 ∧ u-v = 0 :=
  ⟨u,hu,e,sub_self u⟩

end BMSZ.AC.IdealTransfer
