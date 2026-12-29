import CombUnipotent.Howe.QuadraticMap
import CombUnipotent.Howe.PhaseFunctionals

/-!
# Equivariant quadratic symbols on the classical pair

The compact actions are isometries for the signed trace form. This
identifies their invariant quadratics with the symbols of centralizing
endomorphisms. Infinitesimal actions of the opposite group give examples.
-/

noncomputable section
namespace BMSZ.Howe
open Module ClassicalSpace

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  (H : ClassicalSpace E) {G : Set (End ℂ E)}

def Preserves (G : Set (End ℂ E)) : Prop :=
  ∀ g ∈ G, Function.Surjective g ∧ ∀ x y, H.B (g x) (g y) = H.B x y

theorem symbol_mem (hp : Preserves H G) {T : End ℂ E} (hT : Centralizes G T) :
    (fun x ↦ H.B x (T x)) ∈ invariant G 2 := by
  refine ⟨?_, fun g hg x ↦ ?_⟩
  · let b := finBasis ℂ E
    have h : (fun x ↦ H.B x (T x)) =
        ∑ i, (⇑(b.coord i)) * ⇑((H.B (b i)).comp T) := by
      ext x
      conv_lhs => arg 1; rw [← b.sum_repr x]
      rw [Finset.sum_apply, map_sum, LinearMap.sum_apply]
      simp [Basis.coord_apply]
    rw [h]
    let _ : NormedAddCommGroup E := H.polarInner.toNormedAddCommGroup
    let _ : InnerProductSpace ℂ E := InnerProductSpace.ofCore H.polarInner.toCore
    rw [homogeneous_eq_fischer]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    simpa only [pow_one] using Fischer.dual_product (i := 1) (j := 1)
      (b.coord i) ((H.B (b i)).comp T)
  change H.B (g x) (T (g x)) = H.B x (T x)
  rw [hT g hg, (hp g hg).2]

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W) [FiniteDimensional ℂ V]
  (hd : C.IsHoweDual D)

theorem pre_preserves : Preserves (C.howeSpace D hd) (C.preHowe W) := by
  rintro _ ⟨k, rfl⟩
  exact ⟨(howeAction (k.val, (1 : W ≃ₗ[ℂ] W))).surjective,
    C.howeAction_mem_isometryGroup D hd k.prop.1.1 D.isometryGroup.one_mem⟩

theorem post_preserves : Preserves (C.howeSpace D hd) (D.postHowe V) := by
  rintro _ ⟨k, rfl⟩
  exact ⟨(howeAction ((1 : V ≃ₗ[ℂ] V), k.val)).surjective,
    C.howeAction_mem_isometryGroup D hd C.isometryGroup.one_mem k.prop.1.1⟩

variable [FiniteDimensional ℂ W]

include hd

theorem postSymbol_mem (A : End ℂ W) :
    (fun f ↦ C.postSymbol D f A) ∈ invariant (C.preHowe W) 2 := by
  apply symbol_mem (C.howeSpace D hd) (pre_preserves C D hd)
    (T := LinearMap.llcomp ℂ V W W A)
  rintro _ ⟨k, rfl⟩ f
  rfl

theorem preSymbol_mem (A : End ℂ V) :
    (fun f ↦ C.preSymbol D f A) ∈ invariant (D.postHowe V) 2 := by
  apply symbol_mem (C.howeSpace D hd) (post_preserves C D hd)
    (T := (LinearMap.llcomp ℂ V V W).flip A)
  rintro _ ⟨k, rfl⟩ f
  rfl

end BMSZ.Howe
