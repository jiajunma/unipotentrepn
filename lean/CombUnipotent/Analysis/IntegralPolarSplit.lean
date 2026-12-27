import CombUnipotent.Analysis.IntegralPolarRetraction

/-! # Splitting a finite module and restricting a polynomial action to a finite span -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre
open Module MvPolynomial BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit Regular
open scoped Classical TensorProduct

universe u
variable {E : Type u} {V G F T : Type*} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup T] [Module ℂ T] {Q : ClassicalSpace V} {s : Cover G Q}
  {f : G → E} {h : G → F}

variable {L : Type*} [Group L] {i : L →* G} {D : G →* Module.End ℂ E}
  {U : Submodule ℂ E} {p : Module.End ℂ E}

theorem Projectable.split [FiniteDimensional ℂ V] [FiniteDimensional ℂ E]
    (h : Projectable.{u} s i) (hD : Algebraic s D)
    (hu : Invariant (D.comp i) U) :
    ∃ p, Retraction U p ∧ ∀ l x, p (D (i l) x) = D (i l) (p x) := by
  obtain ⟨f,hf,he,hc⟩ := h hD U hu
  obtain ⟨p,hp,hi⟩ := hf.average
  refine ⟨p,⟨fun x ↦ ?_,fun x hx ↦ ?_⟩,fun l x ↦ ?_⟩
  · apply (Submodule.Quotient.mk_eq_zero U).mp
    apply Fock.dual_ext
    intro φ
    rw [map_zero]
    exact hp ((φ.comp U.mkQ).comp (LinearMap.applyₗ x)) 0 (fun g ↦ by
      change φ (U.mkQ (f g x)) = 0
      rw [show U.mkQ (f g x) = 0 from (Submodule.Quotient.mk_eq_zero U).mpr ((he g).1 x),map_zero])
  · apply Fock.dual_ext
    intro φ
    exact hp (φ.comp (LinearMap.applyₗ x)) (φ x) (fun g ↦ congrArg φ ((he g).2 x hx))
  have ht := DFunLike.congr_fun (hi (i l) (conjugation D (i l)) (fun g ↦ (hc l g).symm))
    (D (i l) x)
  have hz : D (i l)⁻¹ (D (i l) x) = x := by
    rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one]; rfl
  rw [conjugation_apply,hz] at ht
  exact ht.symm

theorem Algebraic.finite (h : Algebraic s D) (x : E) :
    ∃ T : Submodule ℂ E, T.FG ∧ Invariant D T ∧ x ∈ T := by
  let f := fun g ↦ D g x
  let T := Submodule.span ℂ (Set.range f)
  refine ⟨T,(h x).span_finite,?_,?_⟩
  · intro g
    suffices hp : T ≤ T.comap (D g) from fun _ hy ↦ hp hy
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    apply Submodule.subset_span
    exact ⟨g*k,by simp only [f,map_mul,mul_apply_eq_comp]⟩
  exact Submodule.subset_span ⟨1,by simp [f]⟩

theorem Algebraic.contains (h : Algebraic s D) (A : E →ₗ[ℂ] F) (ha : Function.Surjective A)
    {T : Submodule ℂ F} (ht : T.FG) :
    ∃ B : Submodule ℂ E, B.FG ∧ Invariant D B ∧ T ≤ B.map A := by
  obtain ⟨w,rfl⟩ := ht
  induction w using Finset.induction_on with
  | empty => exact ⟨⊥,Submodule.fg_bot,by simp [Invariant],by simp⟩
  | insert x w _ ih =>
    obtain ⟨B,hb,hi,ht⟩ := ih
    obtain ⟨y,hy⟩ := ha x
    obtain ⟨C,hc,hj,hm⟩ := h.finite y
    refine ⟨B ⊔ C,hb.sup hc,?_,?_⟩
    · intro g z hz
      obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hz
      rw [map_add]
      exact Submodule.mem_sup.mpr ⟨_,hi g _ hu,_,hj g _ hv,rfl⟩
    rw [Finset.coe_insert,Submodule.span_insert,sup_le_iff,Submodule.span_singleton_le_iff_mem]
    exact ⟨⟨y,Submodule.mem_sup_right hm,hy⟩,ht.trans (Submodule.map_mono le_sup_left)⟩

def restrict (D : G →* Module.End ℂ E) {B : Submodule ℂ E}
    (hb : Invariant D B) : G →* Module.End ℂ B where
  toFun g := (D g).restrict (hb g)
  map_one' := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change D 1 z.val = z.val
    rw [map_one]; rfl
  map_mul' := by
    intro g h
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change D (g*h) z.val = D g (D h z.val)
    rw [map_mul,mul_apply_eq_comp]

theorem Algebraic.restrict {B : Submodule ℂ E} (h : Algebraic s D) (hb : Invariant D B) :
    Algebraic s (OrbitFibre.restrict D hb) := by
  obtain ⟨C,hc⟩ := B.exists_isCompl
  intro x
  have he (g) : B.projectionOnto C hc (D g x.val) = OrbitFibre.restrict D hb g x :=
    Submodule.projectionOnto_apply_left hc (OrbitFibre.restrict D hb g x)
  simpa only [he] using (h x.val).post (B.projectionOnto C hc)

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre
