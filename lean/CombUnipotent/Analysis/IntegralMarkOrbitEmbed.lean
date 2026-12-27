import CombUnipotent.Analysis.IntegralMarkOrbitSum

/-! # Orthogonal correction and graded embeddings without a real structure -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Graded
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}


open SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

/-- The auxiliary graded form need not have a real structure or a positive metric. -/
theorem isometry_to (A : LinearMap.BilinForm ℂ V) (hn : ∀ v, (∀ w, A v w = 0) → v = 0)
    (he : ∀ v w, A w v = D.ε * A v w) (hx : ∀ v, x (x v) = v)
    (hs : ∀ v w, A (x v) (x w) = D.d * A v w)
    (hd : size x = D.gradingSignature) :
    ∃ i : V →ₗ[ℂ] W, Function.Injective i ∧
      (∀ v w, D.B (i v) (i w) = A v w) ∧ ∀ v, D.S (i v) = i (x v) := by
  obtain ⟨l,hl⟩ := linear_iso hx D.S_sq hd
  let R := (D.B.toDual D.nondegenerate).symm.toLinearMap ∘ₗ
      A.comp l.symm.toLinearMap l.symm.toLinearMap
  have hR (v w : W) : D.B (R v) w = A (l.symm v) (l.symm w) :=
    congrArg (fun u : Module.Dual ℂ W ↦ u w) ((D.B.toDual D.nondegenerate).apply_symm_apply
      (A.comp l.symm.toLinearMap l.symm.toLinearMap v))
  have hi : Function.Injective R := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    apply l.symm.injective
    rw [map_zero]
    exact hn _ fun w ↦ by
      obtain ⟨z,rfl⟩ := l.symm.surjective w
      rw [← hR,hv,map_zero,LinearMap.zero_apply]
  have ha (v w : W) : D.B (R v) w = D.B v (R w) := by
    rw [hR,D.B_swap (R w) v,hR,← he]
  have hc (v : W) : D.S (R v) = R (D.S v) := by
    apply sub_eq_zero.mp
    apply D.nondegenerate.1
    intro w
    rw [map_sub,LinearMap.sub_apply,D.S_move,hR,hR,← inverse_commute l hl,
      ← inverse_commute l hl,← hs,hx,sub_self]
  obtain ⟨p,hp,_⟩ := root_fixes hi
  let u := Polynomial.aeval R p
  refine ⟨u ∘ₗ l.toLinearMap,?_,fun v w ↦ ?_,fun v ↦ (SquareRoot.eval_commute hc p (l v)).trans (congrArg u (hl v))⟩
  · intro v w hv
    apply l.injective
    apply hi
    rw [← hp]
    exact congrArg u hv
  change D.B (u (l v)) (u (l w)) = _
  rw [← SquareRoot.eval_adjoint ha p (u (l v)) (l w)]
  change D.B ((u*u) (l v)) (l w) = _
  rw [show u*u = R from hp,hR,l.symm_apply_apply,l.symm_apply_apply]

variable {T : Type*} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]

theorem embed (hd : C.IsHoweDual D) (hx : x ∈ C.p) (P : ClassicalSpace T)
    (he : P.ε = D.ε) (hs : P.d = D.d)
    (hr : size (C.descentGrading hx) + P.gradingSignature = D.gradingSignature) :
    ∃ f ∈ C.polarization D, C.momentLeft D f = x ∧ (D.B.restrict (range f)).Nondegenerate := by
  let A := (C.descentForm hx).compl₁₂ (LinearMap.fst ℂ _ T) (LinearMap.fst ℂ _ T) +
    P.B.compl₁₂ (LinearMap.snd ℂ (V ⧸ ker x) _) (LinearMap.snd ℂ _ _)
  let z := (C.descentGrading hx).prodMap P.S
  have hA (v w : (V ⧸ ker x) × T) : A v w = C.descentForm hx v.1 w.1 + P.B v.2 w.2 := rfl
  have hz : size z = D.gradingSignature := (size_prod _ _).trans hr
  have hn (v) (hv : ∀ w, A v w = 0) : v = 0 := by
    apply Prod.ext
    · apply (C.descentForm_nondegenerate hx).1
      intro w
      simpa only [hA,map_zero,add_zero] using hv (w,0)
    · apply P.nondegenerate.1
      intro w
      simpa only [hA,map_zero,zero_add] using hv (0,w)
  have hε (v w) : A w v = D.ε * A v w := by
    rw [hA,hA,C.descentForm_swap hx,P.B_swap,he,hd.ε_eq,mul_add]
  have hs' (v w) : A (z v) (z w) = D.d * A v w := by
    change C.descentForm hx (C.descentGrading hx v.1) (C.descentGrading hx w.1) +
      P.B (P.S v.2) (P.S w.2) = _
    rw [C.descentForm_grading,P.B_S,hs,hA,hd.d_eq,mul_add]
  obtain ⟨i,hi,hb,hg⟩ := isometry_to A hn hε
    (fun v ↦ Prod.ext (C.descentGrading_sq hx v.1) (P.S_sq v.2)) hs' hz
  apply (C.exists_momentLeft_iff D hx hd).mpr
  refine ⟨i ∘ₗ LinearMap.inl ℂ _ T,fun _ _ h ↦ congrArg Prod.fst (hi h),?_,?_⟩
  · intro v w
    change D.B (i (v,0)) (i (w,0)) = _
    rw [hb,hA,map_zero,add_zero]
  intro v
  change D.S (i (v,0)) = i (C.descentGrading hx v,0)
  rw [hg]
  exact congrArg i (Prod.ext rfl (map_zero P.S))

end BMSZ.ClassicalSpace.PolarOrbit.Graded
