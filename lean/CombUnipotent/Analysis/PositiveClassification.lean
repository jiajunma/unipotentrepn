import CombUnipotent.Analysis.PositiveNormalize

/-! # Classification and construction of orthogonal sums for all six signatures -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.Classification
open Module ClassicalSpace OrthogonalSum
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)
variable (hε : C.ε = D.ε) (hd : C.d = D.d)

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem direct_B (x y : V × W) :
    (direct C D hε hd).B x y = C.B x.1 y.1 + D.B x.2 y.2 := by
  change C.B x.1 y.1 - -D.B x.2 y.2 = _
  rw [sub_neg_eq_add]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem direct_S (x : V × W) : (direct C D hε hd).S x = (C.S x.1,D.S x.2) := by
  rw [S_apply,direct_L,S_apply,S_apply,← hd]
  rfl

def eigenspaces (z : ℂ) : (direct C D hε hd).S.eigenspace z ≃ₗ[ℂ]
    C.S.eigenspace z × D.S.eigenspace z where
  toFun x :=
    (⟨x.val.1,Module.End.mem_eigenspace_iff.mpr (congrArg Prod.fst
      ((direct_S C D hε hd x.val).symm.trans (Module.End.mem_eigenspace_iff.mp x.property)))⟩,
     ⟨x.val.2,Module.End.mem_eigenspace_iff.mpr (congrArg Prod.snd
      ((direct_S C D hε hd x.val).symm.trans (Module.End.mem_eigenspace_iff.mp x.property)))⟩)
  invFun y := ⟨(y.1.val,y.2.val),Module.End.mem_eigenspace_iff.mpr
    ((direct_S C D hε hd _).trans (Prod.ext (Module.End.mem_eigenspace_iff.mp y.1.property)
      (Module.End.mem_eigenspace_iff.mp y.2.property)))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem direct_signature : (direct C D hε hd).gradingSignature =
    (C.gradingSignature.1 + D.gradingSignature.1,C.gradingSignature.2 + D.gradingSignature.2) :=
  Prod.ext ((eigenspaces C D hε hd 1).finrank_eq.trans Module.finrank_prod)
    ((eigenspaces C D hε hd (-1)).finrank_eq.trans Module.finrank_prod)

theorem classify (hs : C.gradingSignature = D.gradingSignature) (hε : C.ε = D.ε) (hd : C.d = D.d) :
    ∃ e : V ≃ₗ[ℂ] W, (∀ x, e (C.J x) = D.J (e x)) ∧
      (∀ x, e (C.L x) = D.L (e x)) ∧ ∀ x y, D.B (e x) (e y) = C.B x y := by
  obtain ⟨f,hJ,hL⟩ := linear C D hε hd hs
  obtain ⟨e,hj,hl,he⟩ := polar C D hε hd hJ hL
  refine ⟨e,hj,hl,fun x y ↦ ?_⟩
  obtain ⟨v,rfl⟩ := Polar.Conjugacy.L_surj C x
  obtain ⟨w,rfl⟩ := C.J_surjective y
  rw [hl,hj]
  exact he v w

variable {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (T : ClassicalSpace U)

theorem orthogonal
    (hC : T.ε = C.ε) (hD : T.ε = D.ε) (kC : T.d = C.d) (kD : T.d = D.d)
    (hp : C.gradingSignature.2 + D.gradingSignature.1 = T.gradingSignature.1)
    (hq : C.gradingSignature.1 + D.gradingSignature.2 = T.gradingSignature.2) :
    Nonempty (OrthogonalSum T C D) := by
  have h₁ : C.opposite.ε = D.ε := hC.symm.trans hD
  have h₂ : C.opposite.d = D.d := kC.symm.trans kD
  let P := direct C.opposite D h₁ h₂
  have hs : T.gradingSignature = P.gradingSignature := by
    rw [direct_signature,C.gradingSignature_swap C.opposite C.opposite_S]
    exact Prod.ext hp.symm hq.symm
  obtain ⟨e,hj,hl,he⟩ := classify T P hs hC kC
  exact ⟨⟨e,fun x y ↦ (he x y).symm.trans (direct_B _ _ _ _ _ _),hj,
    fun x ↦ (hl x).trans (direct_L _ _ _ _ _)⟩⟩

end BMSZ.Analysis.Symplectic.Classification
