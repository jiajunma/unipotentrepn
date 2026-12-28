import CombUnipotent.Theory.SiegelRankOneCore

/-! # Globalization of a morphism on compact-finite vectors -/

noncomputable section

namespace BMSZ.Theory.SiegelRankOne
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module

open QuotientDual StarExact.IntegralTests
variable {K G : Type} {ι : K → G} {χ : K → ℂ}
  {Y : Type} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {ρ : G → Y →L[ℂ] Y}
variable {I : Type} {X : I → Type}
  [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)] [∀ i, TopologicalSpace (X i)]
  {π : ∀ i, G → X i →L[ℂ] X i} (C : ∀ i, Core ι χ (π i)) (D : Core ι χ ρ)

def embed (v : ∀ i, (C i).V) : ∀ i, X i := fun i ↦ (v i).val

theorem embed_injective : Function.Injective (embed C) :=
  fun _ _ h ↦ funext (fun i ↦ Subtype.ext (congrFun h i))

theorem embed_dense : DenseRange (embed C) :=
  DenseRange.piMap (fun i ↦ (C i).dense)

def Equivariant (π : ∀ i, G → X i →L[ℂ] X i) (ρ : G → Y →L[ℂ] Y)
    (F : (∀ i, X i) →L[ℂ] Y) : Prop :=
  ∀ g x, F (piAct π g x) = ρ g (F x)

/-- Classical facts for registered Casselman-Wallach modules. Fullness
is required for every algebraic morphism. Closed range and existence of
compact-finite vectors are stated separately for the group actions. -/
structure Globalization : Prop where
  full : ∀ f : (∀ i, (C i).V) →ₗ[ℂ] D.V,
    Algebra.Intertwines (fun i ↦ (C i).alg) D.alg f →
    ∃ F : (∀ i, X i) →L[ℂ] Y, Equivariant π ρ F ∧ ∀ v, F (embed C v) = (f v).val
  closed : ∀ F : (∀ i, X i) →L[ℂ] Y, Equivariant π ρ F → IsClosed (F.range : Set Y)
  finite : ∀ S : Submodule ℂ (∀ i, X i), IsClosed (S : Set (∀ i, X i)) →
    (∀ g x, x ∈ S → piAct π g x ∈ S) → S ≠ ⊥ →
    ∃ x, x ∈ S ∧ x ≠ 0 ∧ ∀ i, FiniteOrbit ι (π i) (x i)

namespace Globalization
variable {C D} [T2Space Y] (h : Globalization C D) (F : (∀ i, X i) →L[ℂ] Y)

include h in
theorem injective (he : Equivariant π ρ F)
    (hf : Function.Injective (F ∘ embed C)) : Function.Injective F := by
  apply (LinearMap.ker_eq_bot (f := F.toLinearMap)).mp
  by_contra hn
  have hs (g : G) (x) (hx : x ∈ F.ker) : piAct π g x ∈ F.ker := by
    change F x = 0 at hx
    change F _ = 0
    rw [he g x,hx,map_zero]
  obtain ⟨x,hx,hnx,ho⟩ := h.finite F.ker F.isClosed_ker hs hn
  let v : ∀ i, (C i).V := fun i ↦ ⟨x i,((C i).finite _).mpr (ho i)⟩
  have hv : v = 0 := hf (show F x = F 0 from
    (show F x = 0 from hx).trans (map_zero F).symm)
  exact hnx (congrArg (embed C) hv)

include h in
theorem lift {f : (∀ i, (C i).V) →ₗ[ℂ] D.V}
    (he : Algebra.Intertwines (fun i ↦ (C i).alg) D.alg f)
    (hi : Function.Injective f) :
    ∃ F : (∀ i, X i) →L[ℂ] Y, Equivariant π ρ F ∧ Function.Injective F ∧
      IsClosed (F.range : Set Y) ∧ ∀ v, F (embed C v) = (f v).val := by
  obtain ⟨G,hg,hv⟩ := h.full f he
  refine ⟨G,hg,h.injective G hg ?_,h.closed G hg,hv⟩
  intro x y hxy
  apply hi
  exact Subtype.ext ((hv x).symm.trans (hxy.trans (hv y)))

end Globalization

end BMSZ.Theory.SiegelRankOne
