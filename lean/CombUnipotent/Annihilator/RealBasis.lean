import CombUnipotent.Annihilator.PositiveClass
import CombUnipotent.Annihilator.HighMatrix
import CombUnipotent.Annihilator.RealCut

/-! # The real simple basis at a regular character -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice} {T : Tensors Q}
    {I J : Type} {Y : HighestLabels B I} {A : SmoothGroup} {F : RealFormData A D}
    {S : RealSetting F} {X : RealLabels S J}

namespace RealProducts
variable (U : RealProducts T X) (c : Central R) (lam : B.Weight)
    (Z : Standards R Y) (P : Products T Y.obj)
    [H : BMSZ.LocalAssumptions.RootAndCentre R]
    [V : BMSZ.LocalAssumptions.HighestCharacters Z]
    [B₀ : BMSZ.LocalAssumptions.FunctorTest Z P U c]

/-- Labels of irreducible pairs over an infinitesimal character. -/
def labels (X : RealLabels S J) (c : Central R) (lam : B.Weight) (q : Q.Q) : Set J :=
  {j | Generalized (c.χ (lam+q.val)) (X.obj j).M}

omit H in
theorem finite_labels (h : FiniteReal X) (q : Q.Q) :
    Finite (labels X c lam q) := (h.2.2 _).to_subtype

variable (q : Q.Q) (hr : R.RegularWeight (lam+q.val))

/-- Construct the basis without specifying Langlands parameters. -/
def based :
    {b : Basis (labels X c lam q) ℂ (Coh (U.product.system c.χ lam)) //
      ∀ i, (b i).val q = irrBasis J i.val} := by
  let j := Function.Embedding.subtype (fun i ↦ i ∈ labels X c lam q)
  let ev : Coh (U.product.system c.χ lam) →ₗ[ℂ] KGroup J :=
    (chart (U.product.invariant c lam H.centre.2 T.invariantCharacters)).value q
  have hv := (U.theorem_4_1 c lam Z P q).2 hr
  have hi : Function.Injective ev := Chart.injective _ hv.1
  have he : LinearMap.range ev = basal (irrBasis J) (Set.range j) := by
    have h : Set.range j = labels X c lam q := Set.ext fun i ↦
      ⟨by rintro ⟨w,rfl⟩; exact w.prop,fun hi ↦ ⟨⟨i,hi⟩,rfl⟩⟩
    rw [h]
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact x.prop.1 q
    intro z hz
    obtain ⟨x,hx⟩ := hv.2 ⟨z,hz⟩
    exact ⟨x,congrArg Subtype.val hx⟩
  refine ⟨basisIn (V := Coh (U.product.system c.χ lam)) (U := KGroup J) (irrBasis J) j
    (f := ev) (hinj := hi) (he := he),fun i ↦ ?_⟩
  exact basisIn_apply (V := Coh (U.product.system c.χ lam)) (U := KGroup J) (irrBasis J) j
    (f := ev) (hinj := hi) (he := he) i

def regularBasis := (U.based c lam Z P q hr).val

theorem basis_value (i : labels X c lam q) :
    (U.regularBasis c lam Z P q hr i).val q = irrBasis J i.val :=
  (U.based c lam Z P q hr).prop i

theorem genuine_at (x : Coh (U.product.system c.χ lam)) :
    Genuine (irrBasis J) (x.val q) ↔ Genuine (U.regularBasis c lam Z P q hr) x := by
  let ev : Coh (U.product.system c.χ lam) →ₗ[ℂ] KGroup J :=
    (chart (U.product.invariant c lam H.centre.2 T.invariantCharacters)).value q
  have hi : Function.Injective ev := Chart.injective _ ((U.theorem_4_1 c lam Z P q).2 hr).1
  exact Genuine.iff_of_hit (V := Coh (U.product.system c.χ lam)) (W := KGroup J)
    (U.regularBasis c lam Z P q hr) (irrBasis J) ev hi Subtype.val (U.basis_value c lam Z P q hr) x

end RealProducts
end BMSZ.Counting.Continuation.AV
