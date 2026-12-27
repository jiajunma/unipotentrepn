import CombUnipotent.Cartans.RealParameterBSubcoset
import CombUnipotent.Cartans.RealParameterDSubcoset
import CombUnipotent.Cartans.RealParameterCMSubcoset
import CombUnipotent.Cartans.RealParameterQSubcoset

/-! # The coherent restriction isomorphism of Counting, Lemma 4.4 -/

noncomputable section

namespace BMSZ.Counting.RealTorus.Coherent
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module

variable {L M V X Y : Type} [AddCommGroup L] [AddCommGroup M]
  [AddCommGroup V] [Module ℂ V] (a : L) (j : M →+ L)
  (P : Submodule ℂ (L → V)) (Q : Submodule ℂ (M → V))

def restrict (F : L → V) (μ : M) : V := F (a + j μ)

def Compatible : Prop := ∀ F ∈ P, restrict a j F ∈ Q

variable {a j P Q} (h : Compatible a j P Q)

def map : P →ₗ[ℂ] Q where
  toFun F := ⟨restrict a j F.val, h _ F.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem map_apply (F : P) (μ : M) : (map h F).val μ = F.val (a + j μ) := rfl

variable (e : X ≃ Y) (b : Basis X ℂ P) (c : Basis Y ℂ Q)

def restrictValues (a : L) (j : M →+ L) (P : Submodule ℂ (L → V)) :
    P →ₗ[ℂ] (M → V) where
  toFun F := restrict a j F.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem compatible_of_basis (hb : ∀ x μ, (b x).val (a + j μ) = (c (e x)).val μ) :
    Compatible a j P Q := by
  have he : restrictValues a j P = Q.subtype ∘ₗ (b.equiv c e).toLinearMap := by
    apply b.ext
    intro x
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Basis.equiv_apply]
    exact funext (hb x)
  intro F hF
  change restrictValues a j P ⟨F,hF⟩ ∈ Q
  rw [he]
  exact (b.equiv c e ⟨F,hF⟩).property

theorem on_basis (hb : ∀ x μ, (b x).val (a + j μ) = (c (e x)).val μ) :
    map h = (b.equiv c e).toLinearMap := by
  apply b.ext
  intro x
  rw [LinearEquiv.coe_toLinearMap, Basis.equiv_apply]
  exact Subtype.ext (funext (hb x))

def equivalence (hb : ∀ x μ, (b x).val (a + j μ) = (c (e x)).val μ) : P ≃ₗ[ℂ] Q :=
  LinearEquiv.ofBijective (map h) (by rw [on_basis h e b c hb]; exact LinearEquiv.bijective _)

theorem equivalence_apply (hb : ∀ x μ, (b x).val (a + j μ) = (c (e x)).val μ)
    (F : P) (μ : M) :
    (equivalence h e b c hb F).val μ = F.val (a + j μ) := rfl

theorem unique_extension (hb : ∀ x μ, (b x).val (a + j μ) = (c (e x)).val μ) (G : Q) :
    ∃! F : P, ∀ μ, F.val (a + j μ) = G.val μ := by
  let E := equivalence (compatible_of_basis e b c hb) e b c hb
  exact ⟨E.symm G, fun μ ↦ congrArg (fun x : Q ↦ x.val μ) (E.apply_symm_apply G),
    fun F hF ↦ E.injective ((show E F = G from Subtype.ext (funext hF)).trans
      (E.apply_symm_apply G).symm)⟩

/-- Alternative proof by Theorem 4.1 at a common regular weight. Both evaluations
must have the same image inside the Grothendieck space. -/
theorem bijective_of_regular (μ : M)
    (hp : Function.Injective (fun F : P ↦ F.val (a + j μ)))
    (hq : Function.Injective (fun F : Q ↦ F.val μ))
    (he : ∀ G : Q, ∃ F : P, F.val (a + j μ) = G.val μ) :
    Function.Bijective (map h) := by
  refine ⟨fun F G hFG ↦ hp (congrArg (fun H : Q ↦ H.val μ) hFG), ?_⟩
  intro G
  obtain ⟨F,hF⟩ := he G
  exact ⟨F,hq hF⟩

end BMSZ.Counting.RealTorus.Coherent
