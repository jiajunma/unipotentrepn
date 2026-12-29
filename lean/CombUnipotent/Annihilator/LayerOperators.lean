import CombUnipotent.Annihilator.PairFiltration

/-! # Operator relations and differential tests on simple layers
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Composition
open Module Wall
open scoped Classical

theorem operator_eq {R : Type} [Ring R] [Algebra ℂ R] {M N : Fibre R}
    {U V : Submodule ℂ M.V} (f : Factor M N U V) {a b : R} (he : M.d a = M.d b) :
  N.d a = N.d b := by
  apply LinearMap.ext
  intro w
  obtain ⟨v, hv⟩ := f.surj w
  subst w
  rw [← f.action a v, ← f.action b v]
  apply congrArg f.q
  apply Subtype.ext
  exact LinearMap.congr_fun he v.val

theorem layer_differential {D : LieData} {A : SmoothGroup} {F : RealFormData A D}
    {S : RealSetting F} {X : HCModule S} {N : Fibre S.PairAlgebra}
    {U V : Submodule ℂ X.joint.V} (f : Factor X.joint N U V)
    (v : V) (l : Dual ℂ N.V) (T : S.K.lie) :
  S.K.Differential T (fun k ↦ l (N.d (FreeAlgebra.ι ℂ (Sum.inr k)) (f.q v)))
    (l (N.d (FreeAlgebra.ι ℂ (Sum.inl (D.gen (F.j.map (S.includeK.diff T))))) (f.q v))) := by
  obtain ⟨L, hL⟩ := (l.comp f.q).exists_extend
  have e : ∀ a : S.PairAlgebra, l (N.d a (f.q v)) = L (X.joint.d a v.val) := by
    intro a
    rw [← f.action]
    exact (LinearMap.congr_fun hL ⟨_, f.stable a v⟩).symm
  simp only [e, X.joint_right, X.joint_left]
  exact X.differential v.val L T

end BMSZ.Counting.Continuation.AV.Composition
