import CombUnipotent.Analysis.NativeCopyFinite

/-!
# Ascending chains in compact types of the polynomial oscillator

Use normal ordering only on the initial space. The subspaces themselves
are stable under the full differential operators, with all lower terms.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock

open MvPolynomial Module
open scoped Classical

variable {X I : Type} [AddCommGroup X] [Module ℂ X]

def InvariantUnder (D : I → Module.End ℂ X) (S : Submodule ℂ X) : Prop :=
  ∀ i x, x ∈ S → D i x ∈ S

abbrev InvariantParts (D : I → Module.End ℂ X) (U : Submodule ℂ X) :=
  {S : Submodule ℂ X // S ≤ U ∧ InvariantUnder D S}

structure NoetherianAction (D : I → Module.End ℂ X) (U : Submodule ℂ X) : Prop where
  stable : InvariantUnder D U
  acc : WellFounded ((· > ·) : InvariantParts D U → _ → Prop)

variable {K ι W : Type} [Group K] [TopologicalSpace K] [CompactSpace K]
  [IsTopologicalGroup K] [Fintype ι] [AddCommGroup W] [Module ℂ W]
  [Algebra (Poly W) (Pol ι)] [IsScalarTower ℂ (Poly W) (Pol ι)]
  {D : I → Module.End ℂ (Pol ι)} {U : Submodule ℂ (Pol ι)}

omit [IsScalarTower ℂ (Poly W) (Pol ι)] in
theorem noetherian_action (h : MomentAction W ι)
    (hU : InvariantUnder D U)
    (hg : ∀ d, ∀ p ∈ U, homogeneousComponent d p ∈ U)
    (hs : ∀ S : InvariantParts D U, ∀ u : Coordinate W,
      ∃ R : Tail ι, ∀ p ∈ S.val, R.op (creation u) p ∈ S.val)
    (F : Submodule (Poly W) (Pol ι)) [IsNoetherian (Poly W) F]
    (hf : ∀ p ∈ U, p ∈ F) : NoetherianAction D U := by
  let f (S : InvariantParts D U) : Submodule (Poly W) F := {
    carrier := {p | p.val ∈ initial S.val}
    zero_mem' := (initial _).zero_mem
    add_mem' := fun ha hb ↦ (initial S.val).add_mem ha hb
    smul_mem' := fun c _ hp ↦ initial_smul h (hs S) c hp }
  have hi (S : InvariantParts D U) (x) (hx : x ∈ initial S.val) : x ∈ F :=
    hf x (initial_le_of_graded hg (initial_mono S.prop.1 hx))
  have strict : StrictMono f := by
    intro S T hst
    refine lt_iff_le_not_ge.mpr ⟨fun _ hx ↦ initial_mono hst.le hx, fun he ↦ hst.not_ge ?_⟩
    apply initial_reflect hst.le
    intro x hx
    exact he (show (⟨x, hi T x hx⟩ : F) ∈ f T from hx)
  have := (inferInstance : IsNoetherian (Poly W) F).wf
  exact ⟨hU, (InvImage.wf f (wellFounded_gt (α := Submodule (Poly W) F))).mono
    (fun _ _ hlt ↦ strict hlt)⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ W]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}

theorem PolynomialMotion.noetherian (r : PolynomialMotion K ι)
    {S : Submodule ℂ (K → ℂ)} [FiniteDimensional ℂ S] (a : S)
    (hs : ∀ k f, f ∈ S → (fun j ↦ f (j*k)) ∈ S)
    (hβ : algebraMap (Poly W) (Pol ι) = pullback β α)
    (hfix : ∀ k (u : Coordinate W), r.op k (creation u) = creation u)
    (hn : r.Rotates W)
    (he : ∀ i k p, D i (r.op k p) = r.op k (D i p))
    (hD : ∀ N : Submodule ℂ (Pol ι), InvariantUnder D N → ∀ u : Coordinate W,
      ∃ R : Tail ι, ∀ p ∈ N, R.op (creation u) p ∈ N) :
    NoetherianAction D (r.atKernel a) := by
  obtain ⟨F, hf, hu⟩ := r.finite_type a hs (of_pullback β α hβ) hfix hn
  have := effective hβ F hf
  exact noetherian_action (of_pullback β α hβ)
    (fun i _ hp ↦ r.postcompose a _ (he i) hp) (r.graded a) (fun N ↦ hD N.val N.prop.2) F hu

end BMSZ.Analysis.SectionTen.Moment.Fock
