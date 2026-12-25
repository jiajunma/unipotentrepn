import CombUnipotent.Orbit.PrimitiveRatio
import CombUnipotent.Orbit.SignedExistence
import CombUnipotent.Orbit.InductionCycle

/-! # Real nilpotent conjugacy under the full real isometry group -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap ClassicalSpace Jordan SYD

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {T S : Module.End ℂ V} {U : Module.End ℂ W}
  {h : RealElement C T} {k : RealElement D U} {l m : ℕ}

theorem Jordan.RealMatch.isometry (A : RealMatch h k) (he : C.ε = D.ε) (hd : C.d = D.d)
    (ht : T^m = 0) (hu : U^m = 0) : ∃ g, Conjugate C D T U g := by
  obtain ⟨f,hf,hb⟩ := A.extend ht hu
  have hr := A.real ht hf hb
  obtain ⟨q,hq,hj⟩ := SquareRoot.real_root (A.unipotent ht hf hb) (ratio_real hr)
  obtain ⟨hi,hx⟩ := adjusted he h.skew k.skew hf hq
  have hc (x) : C.J (correction hq x) = correction hq (C.J x) := hj x
  refine ⟨(correction hq).symm.trans f,⟨he,hd,hi,?_⟩,hx⟩
  intro x
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,hr]
  apply congrArg f
  apply (correction hq).injective
  rw [← hc,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

/-- The primitive indices are complete invariants. A Cartan operator
is used to prove existence, but the intertwiner is required to preserve
only the form and the real structure. -/
theorem real_nilpotent_iff (he : C.ε = D.ε) (hd : C.d = D.d)
    (h : RealElement C T) (k : RealElement D U) (ht : IsNilpotent T) (hu : IsNilpotent U) :
    (∃ g, Conjugate C D T U g) ↔ ∀ n, h.pair n = k.pair n := by
  refine ⟨fun ⟨_,hg⟩ ↦ hg.pair h k,fun hp ↦ ?_⟩
  obtain ⟨l,hl⟩ := ht
  obtain ⟨m,hm⟩ := hu
  obtain ⟨A⟩ := match_of_pairs he hd hp
  exact A.isometry he hd (m := l+m) (pow_eq_zero_of_le (by omega) hl)
    (pow_eq_zero_of_le (by omega) hm)

/-- Equality in exactly the basis of the signed induction cycles.
Independent cutoffs allow different numbers of trailing zero rows. -/
theorem real_orbit_iff (h : RealElement C T) (k : RealElement C S) (ht : T^l = 0)
    (hs : S^m = 0) :
    (∃ f ∈ C.realGroup, ∀ x, S (f x) = f (T x)) ↔ point (h.read l) = point (k.read m) := by
  rw [point_eq]
  simp only [h.read_value ht,k.read_value hs]
  rw [← real_nilpotent_iff rfl rfl h k ⟨l,ht⟩ ⟨m,hs⟩]
  exact ⟨fun ⟨f,hf,he⟩ ↦ ⟨f,⟨rfl,rfl,hf.1,hf.2⟩,he⟩,
    fun ⟨f,hf⟩ ↦ ⟨f,hf.toPreserves.group,hf.act⟩⟩

end BMSZ.Orbit
