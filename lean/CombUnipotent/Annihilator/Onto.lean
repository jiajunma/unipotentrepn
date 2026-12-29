import CombUnipotent.Annihilator.SingleLayer
import CombUnipotent.Annihilator.Extremal
import CombUnipotent.Annihilator.RealBasis

/-! # Translation of a simple pair from a regular dominant weight to the wall -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice} {T : Tensors Q}
    {I J : Type} {Y : HighestLabels B I} {A : SmoothGroup} {F : RealFormData A D}
    {S : RealSetting F} {X : RealLabels S J}

namespace RealProducts
variable (U : RealProducts T X) (c : Central R) (lam : B.Weight)
    (Z : Standards R Y)
    [HV : BMSZ.LocalAssumptions.VermaFiltration Z T]
    [E : BMSZ.LocalAssumptions.VermaEndomorphisms Z]
    [K : BMSZ.LocalAssumptions.VermaKernel Z c]
    [A₀ : BMSZ.LocalAssumptions.ExtremalWeights T c]
    {p q : Q.Q}

omit HV E K A₀ in
theorem isolated_value (f : T.F) (δ : Integrated S (T.obj f))
    (i : labels X c lam q)
    (a : T.Isolates c lam q p f)
    (t : Corner (U.product.action f) (X.obj i.val).M (c.χ (lam+p.val)))
    (x : Coh (U.product.system c.χ lam)) (hx : x.val q = irrBasis J i.val) :
    x.val p = 0 ∨ ∃ j : labels X c lam p, x.val p = irrBasis J j.val := by
  obtain ⟨Y,hY,e,he⟩ := U.pairs f δ i.val
  have hk : TensorCompact (X.obj i.val) Y e := by
    intro k j
    exact ⟨fun l ↦ (U.product.basis f).coord j
      (δ.rep (S.ι.hom (S.includeK.hom k)) (U.product.basis f l)),fun v ↦ he k v j⟩
  have h := t.one_layer e ⊤ (X.simple i.val) hk X.simple hY
  rw [← a.value U.product (fun j ↦ (X.simple j).1) x,hx,Products.tensor,Basis.constr_basis]
  exact h.imp_right fun ⟨⟨j,hj,he⟩,_⟩ ↦ ⟨⟨j,hj⟩,he⟩

include Z HV E K A₀ in
/-- The compact action is retained on each factor. The highest weight
input only concerns ordinary Verma modules. -/
theorem simple_or_zero (hr : R.RegularWeight (lam+q.val))
    (hd : R.DominantWeight (lam+q.val)) (hp : R.DominantWeight (lam+p.val))
    (i : labels X c lam q) (x : Coh (U.product.system c.χ lam))
    (hx : x.val q = irrBasis J i.val) :
    x.val p = 0 ∨ ∃ j : labels X c lam p, x.val p = irrBasis J j.val := by
  obtain ⟨f,hf⟩ := A₀.isolating lam q p hr hd hp
  obtain ⟨g,hg,⟨δ⟩⟩ := U.character f
  have a : T.Isolates c lam q p g := by unfold Tensors.Isolates; rw [← hg]; exact hf
  obtain ⟨t⟩ := Z.corner a U.product (X.obj i.val).M (HCModule.primitive (X.simple i.val) i.prop).1
  exact U.isolated_value c lam g δ i a t x hx

end RealProducts
end BMSZ.Counting.Continuation.AV
