import CombUnipotent.AC.Collapse
import CombUnipotent.AC.LocalAction
import CombUnipotent.AC.Independence
import CombUnipotent.AC.Open

/-! # The cycle of a good filtration on both sheets -/

noncomputable section
namespace BMSZ.AC.Mixed
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {s : Cover G Q} {xs : DualPart}
  {L M N : Type} [AddCommGroup L] [Module (Poly V) L] [AddCommGroup M] [Module (Poly V) M]
  [AddCommGroup N] [Module (Poly V) N]
  {u : G → L →+ L} {v : G → M →+ M} {w : G → N →+ N}

variable {X : Type} [AddCommGroup X] [Module ℂ X] {F F' : Layers V X}

/-- The open-set hypothesis and the annihilating power here use the ideal
of the actual intersection of the orbit closure with the Cartan slice.
The module on the right is the quotient by that same ideal. -/
theorem restrict_8_13 [Module ℂ M] [IsScalarTower ℂ (Poly V) M] [Module.Finite (Poly V) M]
    (hx : (shape Q xs).Nonempty) (hs : ClassicalCover s)
    (d : Compatible s v) (hr : LocallyAlgebraic s (compactOp d)) (h : OnSlice Q M)
    (hp : ∃ n, power M (sliceIdeal Q xs) n = ⊥) (ho : DescendsOnOpen Q xs M) :
    ∃ hm : Stable v (multiple M (sliceIdeal Q xs)),
      (classes s xs).valid v ∧ (classes s xs).valid hm.modulo ∧
      (classes s xs).value v = (classes s xs).value hm.modulo := by
  rw [slice_rank hx] at hp ⊢
  have ha := (local_iff hs).mp hr
  exact ⟨domain_stable (onSlice_valid d ha h hp),
    lemma_8_13 d ha h hp ((descends_iff hx).mp ho)⟩

open scoped TensorProduct

/-- Lemma 8.13 with the base change in the published statement. We
specify its actual action on the spanning pure tensors. -/
theorem tensor_8_13 [Module ℂ M] [IsScalarTower ℂ (Poly V) M] [Module.Finite (Poly V) M]
    (hx : (shape Q xs).Nonempty) (hs : ClassicalCover s)
    (d : Compatible s v) (hr : LocallyAlgebraic s (compactOp d)) (h : OnSlice Q M)
    (hp : ∃ n, power M (sliceIdeal Q xs) n = ⊥) (ho : DescendsOnOpen Q xs M) :
    let I := sliceIdeal Q xs
    let T := ((Poly V ⧸ I) ⊗[Poly V] M)
    ∃ w : G → T →+ T,
      (∀ g (p : Poly V) x, w g (Ideal.Quotient.mk I p ⊗ₜ[Poly V] x) =
        Ideal.Quotient.mk I (MvPolynomial.rename (conjugate (s.rep g⁻¹)) p) ⊗ₜ[Poly V] v g x) ∧
      (classes s xs).valid v ∧ (classes s xs).valid w ∧
        (classes s xs).value v = (classes s xs).value w := by
  obtain ⟨hm,hv,hq,he⟩ := restrict_8_13 hx hs d hr h hp ho
  let I := sliceIdeal Q xs
  let e : ((Poly V ⧸ I) ⊗[Poly V] M) ≃ₗ[Poly V] M ⧸ multiple M I :=
    TensorProduct.quotTensorEquivQuotSMul M I
  have et (p : Poly V) (x : M) : e (Ideal.Quotient.mk I p ⊗ₜ[Poly V] x) =
      (multiple M I).mkQ (p • x) :=
    TensorProduct.quotTensorEquivQuotSMul_mk_tmul I p x
  let w := fun g ↦ e.symm.toLinearMap.toAddMonoidHom.comp
    ((hm.modulo g).comp e.toLinearMap.toAddMonoidHom)
  have hw (g : G) (y) : e.symm (hm.modulo g y) = w g (e.symm y) := by
    exact congrArg (fun z ↦ e.symm (hm.modulo g z)) (e.apply_symm_apply y).symm
  obtain ⟨ht,eq⟩ := value_equiv hq e.symm hw
  refine ⟨w,?_,hv,ht,he.trans eq⟩
  intro g p x
  apply e.symm_apply_eq.mpr
  change hm.modulo g (e (Ideal.Quotient.mk I p ⊗ₜ[Poly V] x)) =
    e (Ideal.Quotient.mk I (MvPolynomial.rename (conjugate (s.rep g⁻¹)) p) ⊗ₜ[Poly V] v g x)
  rw [et,et,Stable.modulo_mk,d.semi]

theorem valid_graded (M : HC s X) (hF : Good F M.K)
    (ha : ∀ u, F.act u = M.D (HC.direction Q u))
    (hp : ∃ m, power F.Gr (output Q xs) m = ⊥) : (classes s xs).valid hF.graded :=
  domain_iff.mpr ⟨M.noetherian hF ha,hp,M.compatible hF ha,M.regular hF⟩

/-- The support power may change. The entire stabilizer class is unchanged.
No central character hypothesis is needed. -/
theorem independent (M : HC s X) (hF : Good F M.K) (hG : Good F' M.K)
    (ha : ∀ u, F.act u = M.D (HC.direction Q u))
    (hb : ∀ u, F'.act u = M.D (HC.direction Q u))
    (hp : ∃ m, power F.Gr (output Q xs) m = ⊥) :
    (∃ n, power F'.Gr (output Q xs) n = ⊥) ∧
    (classes s xs).valid hF.graded ∧ (classes s xs).valid hG.graded ∧
    (classes s xs).value hF.graded = (classes s xs).value hG.graded := by
  have he : F.act = F'.act := funext fun u ↦ (ha u).trans (hb u).symm
  have hq := Good.transfer_power he hF hG hp.choose_spec
  have vf := valid_graded M hF ha hp
  have vg := valid_graded M hG hb hq
  exact ⟨hq,vf,vg,Good.value_eq he hF hG (classes s xs) vf vg⟩

end BMSZ.AC.Mixed
