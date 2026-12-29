import CombUnipotent.AC.Module
import CombUnipotent.AC.Quotient

/-! # The actual compact action on the symbols of a classical module -/

noncomputable section

namespace BMSZ.AC

open Module Analysis.SectionTen.Moment Fock OrbitFibre.Regular OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit

variable {V X G : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [Group G] {Q : ClassicalSpace V} {s : Cover G Q} {F : Layers V X}

theorem by_terms {P : F.Gr → Prop} (hz : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (ht : ∀ n (x : F.space n), P (F.term n x)) (z : F.Gr) : P z := by
  obtain ⟨w,rfl⟩ := F.lower.mkQ_surjective z
  obtain ⟨m,hm⟩ := w.prop.2
  rw [F.expand w m hm]
  exact Finset.sum_induction _ _ ha hz fun i _ ↦ ht i _

namespace HC

variable (M : HC s X) (h : Good F M.K)

theorem move_class (g : G) (n : ℕ) (x : F.space n) :
    h.graded g (F.term n x) = F.term n ⟨M.K g x.val,h.stable g n _ x.prop⟩ :=
  Fock.move_term _ _ n x

theorem scalar (g : G) (c : ℂ) (z : F.Gr) : h.graded g (c • z) = c • h.graded g z := by
  refine BMSZ.AC.by_terms (F := F) (P := fun z ↦ h.graded g (c • z) = c • h.graded g z) ?_ ?_ ?_ z
  · simp
  · intro x y hx hy
    rw [smul_add,map_add,hx,hy,map_add,smul_add]
  intro n x
  rw [← map_smul,M.move_class,M.move_class,← map_smul]
  exact congrArg (F.term n) (Subtype.ext (map_smul _ _ _))

/-- Extend a layer map linearly to the ambient space in order to take matrix
coefficients. Only its values on this layer will be used. -/
theorem extension (F : Layers V X) (n : ℕ) :
    ∃ f : X →ₗ[ℂ] F.Gr, ∀ x : F.space n, f x.val = F.term n x := by
  obtain ⟨p,hp⟩ := (F.space n).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (F.space n).subtype_injective)
  exact ⟨(F.term n).comp p,fun x ↦ congrArg (F.term n) (DFunLike.congr_fun hp x)⟩

theorem regular : Rational s (fun g ↦
    { toFun := h.graded g
      map_add' := map_add _
      map_smul' := M.scalar h g } : G → Module.End ℂ F.Gr) := by
  let P := fun x : F.Gr ↦ ∃ A B, Expression A ∧ Expression B ∧ ∀ g,
    s.vacuum g • h.graded g x =
      A (Infinitesimal.point (s.rep g).toLinearMap) +
        s.vacuum g • B (Infinitesimal.point (s.rep g).toLinearMap)
  intro x
  refine BMSZ.AC.by_terms (F := F) (P := P) ?_ ?_ ?_ x
  · exact ⟨_,_,Expression.constant 0,Expression.constant 0,fun g ↦ by simp⟩
  · rintro x y ⟨_,_,ha,hb,hx⟩ ⟨_,_,hc,hd,hy⟩
    refine ⟨_,_,ha.add hc,hb.add hd,fun g ↦ ?_⟩
    rw [map_add,smul_add,hx,hy,smul_add,add_add_add_comm]
  intro n y
  obtain ⟨f,hf⟩ := extension F n
  obtain ⟨_,_,ha,hb,he⟩ := M.reg y.val
  refine ⟨_,_,ha.post f,hb.post f,fun g ↦ ?_⟩
  rw [M.move_class,← hf,← map_smul,he,map_add,map_smul]

variable [FiniteDimensional ℂ V]

theorem direction_conj (s : Cover G Q) (g : G) (u : Coordinate V) :
    direction Q (conjugate (s.rep g⁻¹) u) =
      ⟨(s.rep g).conj (direction Q u).val,
        Q.conj_mem_g (s.compact g).1 (direction Q u).prop⟩ := by
  let a : Q.p := ⟨_,Q.conj_mem_p (s.compact g) (traceDirection Q u).prop⟩
  suffices traceDirection Q (conjugate (s.rep g⁻¹) u) = a from
    Subtype.ext (congrArg (fun z : Q.p ↦ z.val) this)
  apply ((pairing Q).toDual (pairing_nondegenerate Q)).injective
  rw [traceDirection,LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro x
  change u ((s.rep g⁻¹).conj x.val) = LinearMap.trace ℂ V (a.val * x.val)
  rw [← trace_direction Q u (Q.conj_mem_p (s.compact g⁻¹) x.prop),
    ← LinearMap.trace_conj' _ (s.rep g)]
  congr 1
  ext y
  simp [a,show (s.rep g)⁻¹ = (s.rep g).symm by rfl]

variable (ha : ∀ u, F.act u = M.D (direction Q u))

include ha in
theorem graded_X (g : G) (u : Coordinate V) (z : F.Gr) :
    h.graded g (MvPolynomial.X (R := ℂ) u • z) =
      MvPolynomial.X (R := ℂ) (conjugate (s.rep g⁻¹) u) • h.graded g z := by
  induction z using BMSZ.AC.by_terms with
  | hz => simp
  | ha x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]
  | ht n x =>
    rw [← F.term_act,M.move_class,M.move_class,← F.term_act]
    apply congrArg (F.term _)
    apply Subtype.ext
    change M.K g (F.act u x.val) = F.act _ (M.K g x.val)
    rw [ha,ha,M.cov,direction_conj]

include ha in
theorem compatible : Compatible s h.graded where
  one := by
    intro z
    induction z using BMSZ.AC.by_terms with
    | hz => exact map_zero _
    | ha x y hx hy => rw [map_add,hx,hy]
    | ht n x =>
      rw [M.move_class]
      apply congrArg (F.term n)
      exact Subtype.ext (show M.K 1 x.val = x.val by rw [map_one]; rfl)
  mul := by
    intro g k z
    induction z using BMSZ.AC.by_terms with
    | hz => simp
    | ha x y hx hy => rw [map_add,hx,hy,map_add,map_add]
    | ht n x =>
      rw [M.move_class,M.move_class,M.move_class]
      apply congrArg (F.term n)
      exact Subtype.ext (show M.K (g*k) x.val = M.K g (M.K k x.val) by rw [map_mul]; rfl)
  linear := M.scalar h
  semi := by
    intro g p z
    induction p using MvPolynomial.induction_on generalizing z with
    | C c =>
      rw [MvPolynomial.rename_C,F.smul_eq,F.smul_eq,Symbol.scalar]
      exact M.scalar h g c z
    | add p q hp hq => rw [add_smul,map_add,hp,hq,map_add,add_smul]
    | mul_X p u hp =>
      rw [mul_smul,hp,M.graded_X h ha,map_mul,MvPolynomial.rename_X,mul_smul]

end HC
end BMSZ.AC
