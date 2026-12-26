import CombUnipotent.Fock.Invariant

/-! # Pure tensors and successive Hausdorff coinvariants for arbitrary lower input -/

noncomputable section

namespace BMSZ.UnitaryFock
open Module LinearMap Finset

open BMSZ.Theory Filter Topology

variable {G H K : Type} [Group G] [Group H] [Group K]
  {X : Action (G × H)} {Y : Action (H × K)}
  {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [T2Space V]

/-- Only the canonical jointly continuous bilinear map and its dense
linear span are used from the completed tensor product. -/
structure Tensor (X : Action (G × H)) (P : Action H) (T : Action (G × H)) where
  pure : X.V →ₗ[ℂ] P.V →ₗ[ℂ] T.V
  cont : Continuous fun p : X.V × P.V ↦ pure p.1 p.2
  total : Dense (Submodule.span ℂ
    (Set.range (fun p : X.V × P.V ↦ pure p.1 p.2)) : Set T.V)
  action : ∀ g h x p, pure (X.act (g,h) x) (P.act h p) = T.act (g,h) (pure x p)

variable {P : Action H} {T : Action (G × H)} {Z : Action G}

theorem Tensor.zero (D : Tensor X P T) {q : T.V →L[ℂ] V}
    (hq : ∀ x p, q (D.pure x p) = 0) (w : T.V) : q w = 0 := by
  suffices q = 0 from DFunLike.congr_fun this w
  apply ContinuousLinearMap.ext_on D.total
  rintro _ ⟨⟨x,p⟩,rfl⟩
  exact hq x p

theorem quotient_invariant {q : T.V →L[ℂ] Z.V}
    (hq : LinearMap.ker q.toLinearMap = T.relations) (h : H) (v : T.V) :
    q (T.act (1,h) v) = q v := by
  rw [← sub_eq_zero,← map_sub]
  change T.act (1,h) v - v ∈ LinearMap.ker q.toLinearMap
  rw [hq,Action.relations]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨h,v,rfl⟩)

variable {S : Action K} {R : Action (H × K)}

theorem Model.pure_zero (D : Model X Y) (U : Tensor X P T) (L : Tensor Y S R)
    {q : T.V →L[ℂ] Z.V} {r : R.V →L[ℂ] P.V}
    (hq : LinearMap.ker q.toLinearMap = T.relations)
    (hr : ∀ h w, r (R.act (h,1) w) = P.act h (r w)) (x y z) :
    q (U.pure x (r (L.pure y z))) = 0 := by
  let e := r.toLinearMap.comp (L.pure.flip z)
  let f := (U.pure.compl₂ e).compr₂ q.toLinearMap
  have hc : Continuous fun p : X.V × Y.V ↦ f p.1 p.2 :=
    q.continuous.comp (U.cont.comp (continuous_fst.prodMk
      (r.continuous.comp (L.cont.comp (continuous_snd.prodMk continuous_const)))))
  have hf : Invariant X Y f := by
    intro h a b
    change q (U.pure (X.act (1,h) a) (r (L.pure (Y.act (h,1) b) z))) =
      q (U.pure a (r (L.pure b z)))
    have hl := L.action h 1 b z
    rw [map_one,one_apply_eq_self] at hl
    rw [hl,hr,U.action,quotient_invariant hq]
  exact D.vanish hc hf x y

/-- The output of the printed two lifts vanishes, irrespective of
the representation S supplied to the lower one. -/
theorem Model.two_lifts_zero (D : Model X Y) (U : Tensor X P T) (L : Tensor Y S R)
    (lower : R.Coinvariants P) (upper : T.Coinvariants Z) : Subsingleton Z.V := by
  obtain ⟨q,hqsur,_,hq,_⟩ := upper
  obtain ⟨r,hrsur,_,_,hr⟩ := lower
  have hz : ∀ z : Z.V, z = 0 := by
    intro z
    obtain ⟨v,rfl⟩ := hqsur z
    refine U.zero (q := q) ?_ v
    intro x p
    obtain ⟨w,rfl⟩ := hrsur p
    let t : R.V →L[ℂ] Z.V := {
      toLinearMap := q.toLinearMap.comp ((U.pure x).comp r.toLinearMap)
      cont := q.continuous.comp
        (U.cont.comp (continuous_const.prodMk r.continuous)) }
    exact L.zero (q := t) (D.pure_zero U L hq hr x) w
  exact ⟨fun u v ↦ (hz u).trans (hz v).symm⟩

theorem Model.not_simple (D : Model X Y) (U : Tensor X P T) (L : Tensor Y S R)
    (lower : R.Coinvariants P) (upper : T.Coinvariants Z) : ¬ Z.Simple := by
  intro hs
  have := D.two_lifts_zero U L lower upper
  exact (not_nontrivial Z.V) hs.1

end BMSZ.UnitaryFock
