import CombUnipotent.Analysis.CartanLieSplit

/-! # A Cartan basis from only the positive root vectors and a dimension bound -/

noncomputable section
namespace BMSZ.Analysis.Polar.Lie
open ClassicalSpace RootDensity
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V}

variable {R : Signature} {H : Seed C R} {χ : Coord R.rank → ℝ}
  {A : Module.End ℂ V}

namespace Positive
open Tangent

variable (P : Positive H) {m : ℕ} (e : (Fin m → ℝ) ≃ₗ[ℝ] central H)

def assemble : Space R m →ₗ[ℝ] real C where
  toFun w := ⟨P.join (fun i ↦ w (.inl (.inl (.inl i)))) (fun i ↦ w (.inl (.inl (.inr i))))
    (e (fun j ↦ w (.inl (.inr j)))) (fun i ↦ w (.inr i)),P.join_mem _ _ _ _⟩
  map_add' w v := by
    apply Subtype.ext
    let f (i : R.Positive) : Axes R m := .inl (.inl (.inl i))
    let g (i : R.Positive) : Axes R m := .inl (.inl (.inr i))
    let h (j : Fin m) : Axes R m := .inl (.inr j)
    let k (i : Fin R.rank) : Axes R m := .inr i
    change P.join (w ∘ f + v ∘ f) (w ∘ g + v ∘ g) (e (w ∘ h + v ∘ h)) (w ∘ k + v ∘ k) =
      P.join (w ∘ f) (w ∘ g) (e (w ∘ h)) (w ∘ k) +
      P.join (v ∘ f) (v ∘ g) (e (v ∘ h)) (v ∘ k)
    simp only [join,map_add,Submodule.coe_add]
    abel
  map_smul' c w := by
    apply Subtype.ext
    let f (i : R.Positive) : Axes R m := .inl (.inl (.inl i))
    let g (i : R.Positive) : Axes R m := .inl (.inl (.inr i))
    let h (j : Fin m) : Axes R m := .inl (.inr j)
    let k (i : Fin R.rank) : Axes R m := .inr i
    change P.join (c • w ∘ f) (c • w ∘ g) (e (c • w ∘ h)) (c • w ∘ k) =
      c • P.join (w ∘ f) (w ∘ g) (e (w ∘ h)) (w ∘ k)
    simp only [join,map_smul,Submodule.coe_smul_of_tower,LinearMap.map_smul_of_tower,smul_add]

theorem assemble_inj : Function.Injective (P.assemble e) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w h
  have he : P.join (fun i ↦ w (.inl (.inl (.inl i)))) (fun i ↦ w (.inl (.inl (.inr i))))
      (e (fun j ↦ w (.inl (.inr j)))) (fun i ↦ w (.inr i)) = 0 := congrArg Subtype.val h
  obtain ⟨hx,hy,hz,hv⟩ := P.inject he
  have he' := e.injective (hz.trans (map_zero _).symm)
  funext i
  rcases i with (((i|i)|i)|i)
  · exact congrFun hx i
  · exact congrFun hy i
  · exact congrFun he' i
  · exact congrFun hv i

theorem assemble_surj [FiniteDimensional ℂ V] (hs : Small C R) :
    Function.Surjective (P.assemble e) := by
  intro A
  obtain ⟨x,y,z,v,he⟩ := P.onto hs A.property
  obtain ⟨u,rfl⟩ := e.surjective z
  exact ⟨Sum.elim (Sum.elim (Sum.elim x y) u) v,Subtype.ext he⟩

theorem fixed (w : Space R m) :
    C.theta (P.assemble e w).val = (P.assemble e w).val ↔ w ∈ Tangent.compact R m := by
  let x := fun i ↦ w (.inl (.inl (.inl i)))
  let y := fun i ↦ w (.inl (.inl (.inr i)))
  let u := fun i ↦ w (.inl (.inr i))
  let t := fun i ↦ w (.inr i)
  change C.theta (P.join x y (e u) t) = P.join x y (e u) t ↔ _
  rw [theta_join]
  constructor
  · intro h
    have he : (Sum.elim (Sum.elim (Sum.elim y x) u) (-t) : Space R m) = w :=
      P.assemble_inj e (Subtype.ext h)
    refine ⟨fun i ↦ congrFun he (.inl (.inl (.inl i))),fun i ↦ ?_⟩
    have h' : -t i = t i := congrFun he (.inr i)
    change t i = 0
    linarith
  · intro h
    have he : y = x := funext h.1
    have ht : t = 0 := funext h.2
    rw [he,ht,neg_zero]

def basis [FiniteDimensional ℂ V] (hs : Small C R) : Basis H m where
  e := LinearEquiv.ofBijective (P.assemble e) ⟨P.assemble_inj e,P.assemble_surj e hs⟩
  fixed := P.fixed e
  diag t i := by
    change P.join 0 0 (e 0) t (H.D.b i) = _
    rw [join,map_zero,map_zero,map_zero,Submodule.coe_zero,add_zero,add_zero,zero_add]
    exact gen_basis H t i
  weights t w :=
    P.scales_join (fun i ↦ w (.inl (.inl (.inl i)))) (fun i ↦ w (.inl (.inl (.inr i))))
      (e (fun j ↦ w (.inl (.inr j)))) (fun i ↦ w (.inr i)) t

def complete [FiniteDimensional ℂ V] (hs : Small C R) : Basis H (Module.finrank ℝ (central H)) :=
  P.basis (Module.finBasis ℝ (central H)).equivFun.symm hs

end Positive
end BMSZ.Analysis.Polar.Lie
