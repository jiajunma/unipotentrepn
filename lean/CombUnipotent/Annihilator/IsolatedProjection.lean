import CombUnipotent.Annihilator.IsolatingWeight
import CombUnipotent.Annihilator.Onto

/-! # The isolating tensor in coherent families and on the Verma flag -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}


namespace Tensors
variable (T : Tensors Q) (c : Central R)

theorem extremal_input : BMSZ.LocalAssumptions.ExtremalWeights T c :=
  ⟨T.isolating c⟩

/-- A common tensor works for every coefficient category at once.
The same choice isolates the correct standard in every Verma flag. -/
theorem isolated_projection (lam : B.Weight) (q p : Q.Q)
    (hr : R.RegularWeight (lam+q.val)) (hd : R.DominantWeight (lam+q.val))
    (hp : R.DominantWeight (lam+p.val)) :
    ∃ f, T.Isolates c lam q p f ∧
      (∀ {J : Type} {M : J → Fibre D.U} (P : Products T M),
        (∀ j, Nontrivial (M j).V) → ∀ x : Coh (P.system c.χ lam),
          Products.project M (c.χ (lam+p.val)) (P.tensor f (x.val q)) = x.val p) ∧
      ∀ l : List B.Weight,
        (l : Multiset B.Weight) = (T.weights f).map (fun β ↦ lam + q.val + β.val) →
        (l : Multiset B.Weight).filter (fun a ↦ c.χ a = c.χ (lam+p.val)) = {lam+p.val} := by
  obtain ⟨f,hf⟩ := T.isolating c lam q p hr hd hp
  exact ⟨f,hf,fun P live x ↦ hf.value P live x,fun _ hl ↦ hf.shifted hl⟩

end Tensors

variable {J : Type} {A : SmoothGroup} {F : RealFormData A D}
  {S : RealSetting F} {X : RealLabels S J}

namespace RealProducts
variable (U : RealProducts T X) (c : Central R) (lam : B.Weight)
    (Z : Standards R Y)
    [HV : BMSZ.LocalAssumptions.VermaFiltration Z T]
    [E : BMSZ.LocalAssumptions.VermaEndomorphisms Z]
    [K : BMSZ.LocalAssumptions.VermaKernel Z c]
    {p q : Q.Q}

include Z HV E K in
/-- The three ordinary Verma inputs suffice for the real application. -/
theorem simple_or_zero_of_verma (hr : R.RegularWeight (lam+q.val))
    (hd : R.DominantWeight (lam+q.val)) (hp : R.DominantWeight (lam+p.val))
    (i : labels X c lam q) (x : Coh (U.product.system c.χ lam))
    (hx : x.val q = irrBasis J i.val) :
    x.val p = 0 ∨ ∃ j : labels X c lam p, x.val p = irrBasis J j.val := by
  letI := T.extremal_input c
  exact U.simple_or_zero c lam Z hr hd hp i x hx

end RealProducts
end BMSZ.Counting.Continuation.AV
