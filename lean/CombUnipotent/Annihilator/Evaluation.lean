import CombUnipotent.Annihilator.Invariant
import CombUnipotent.Annihilator.TransferFamily

/-! # Counting 4.1 on actual tensor and block presentations -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice} {T : Tensors Q}
  {I J : Type} {Y : HighestLabels B I} {A : SmoothGroup} {F : RealFormData A D}
  {S : RealSetting F} {X : RealLabels S J}

/-- Once existence is known, the coherent equations imply Definition 3.1
by evaluating a lift of every class. -/
theorem family_of_surjective {G L V : Type} [Group G] [AddCommGroup L] [AddCommGroup V] [Module ℂ V]
    {P : RealTorus.Coherent.System L V} {C : Coset G L} (w : P.Invariant C)
    (ev : ∀ q, Function.Surjective (P.evaluation q)) : LambdaFamily P C := by
  refine ⟨w.block,fun f q ↦ ?_⟩
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨Ψ,hΨ⟩ := ev q ⟨v,hv⟩
  rw [← show Ψ.val q = v from congrArg Subtype.val hΨ,Ψ.prop.2]
  apply multiset_sum_mem
  intro z hz
  obtain ⟨β,hβ,rfl⟩ := Multiset.mem_map.mp hz
  exact Submodule.mem_iSup_of_mem β (Submodule.mem_iSup_of_mem hβ (Ψ.prop.1 _))

namespace RealProducts
variable (U : RealProducts T X) (c : Central R) (lam : B.Weight)
  (Z : Standards R Y) (P : Products T Y.obj)

/-- The singular part uses no regular evaluation theorem on the real side. -/
theorem surjective (hg : RootGeometry R) (ho : CentreOrbits R) (ht : InvariantCharacters T)
    (ha : OrbitCharacters T) (hf : Z.TensorIdentity P) (test : VermaTest Z P U c) (μ : Q.Q) :
    Function.Surjective ((U.product.system c.χ lam).evaluation μ) := by
  intro x
  obtain ⟨w,hw⟩ := hg.hasDominant Q (lam+μ.val)
  have hx : x.val ∈ Products.block (fun i ↦ (X.obj i).M) (c.χ (w.val (lam+μ.val))) := by
    rw [← (ho c _ _).mpr ⟨w,rfl⟩]
    exact x.prop
  obtain ⟨Φ,hΦ⟩ := Programs.transfer P U.product c lam (test _ hw _ hx) hg ho ht ha
    (fun i ↦ (Y.simple i).1) μ (Z.family P c lam ho ht hf w) rfl
  exact ⟨Φ,Subtype.ext hΦ⟩

variable [H : BMSZ.LocalAssumptions.RootAndCentre R]
  [C : BMSZ.LocalAssumptions.FiniteCharacters T]
  [V : BMSZ.LocalAssumptions.HighestCharacters Z]
  [E : BMSZ.LocalAssumptions.FunctorTest Z P U c]
include Z P H C V E

theorem theorem_4_1 (μ : Q.Q) :
    Function.Surjective ((U.product.system c.χ lam).evaluation μ) ∧
      (R.RegularWeight (lam+μ.val) →
        Function.Bijective ((U.product.system c.χ lam).evaluation μ)) := by
  have sur := U.surjective c lam Z P R.root_geometry H.centre.2 T.invariantCharacters C.orbits
    (V.tensor P) E.faithful μ
  exact ⟨sur,fun h ↦ ⟨U.product.injective c lam R.root_geometry H.centre.2 T.invariantCharacters C.orbits
    (fun i ↦ (X.simple i).1) μ h,sur⟩⟩

theorem family : LambdaFamily (U.product.system c.χ lam) (Q.action lam) :=
  family_of_surjective (U.product.invariant c lam H.centre.2 T.invariantCharacters)
    (fun μ ↦ (U.theorem_4_1 c lam Z P μ).1)

end RealProducts

end BMSZ.Counting.Continuation.AV
