import CombUnipotent.AC.Geometry
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.SimpleModule.Basic

/-! # The tangent criterion for reduced fibres, JAMS Lemma 8.18

A nonzero nilradical has a simple quotient supported at a closed point.
Formal smoothness splits the reduction, making that quotient visible to
a point derivation. This argument works on any affine chart over the base
point. Only the reduction of the fibre needs to be smooth.
-/

noncomputable section

namespace BMSZ.AC

section Point

variable {D C : Type} [CommRing D] [CommRing C] [Algebra ℂ D] [Algebra ℂ C]
  [Algebra.FiniteType ℂ D]

/-- A nonzero ideal in an affine algebra has a nonzero map to a closed
residue field. The character in the equivariance law is the same point. -/
theorem point_quotient (J : Ideal D) (hJ : J ≠ ⊥) :
    ∃ (x : D →ₐ[ℂ] ℂ) (l : J →ₗ[ℂ] ℂ),
      (∀ a : D, ∀ u : J, l (a • u) = x a * l u) ∧ ∃ u, l u = 1 := by
  let : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing ℂ D
  let : Nontrivial J := Submodule.nontrivial_iff_ne_bot.mpr hJ
  obtain ⟨S, hS, _⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule D J)).resolve_left bot_ne_top
  obtain ⟨m, hm, ⟨e⟩⟩ :=
    isSimpleModule_iff_quot_maximal.mp (isSimpleModule_iff_isCoatom.mpr hS)
  let : Field (D ⧸ m) := Ideal.Quotient.field m
  let : Module.Finite ℂ (D ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℂ _
  let φ : (D ⧸ m) →ₐ[ℂ] ℂ := IsAlgClosed.lift
  let q : J →ₗ[D] D ⧸ m := e.toLinearMap.comp S.mkQ
  refine ⟨φ.comp (Ideal.Quotient.mkₐ ℂ m), φ.toLinearMap.comp (q.restrictScalars ℂ), ?_, ?_⟩
  · intro a u
    change φ (q (a • u)) = φ (Ideal.Quotient.mk m a) * φ (q u)
    rw [map_smul, ← map_mul]
    rfl
  · obtain ⟨u, hu⟩ := (e.surjective.comp S.mkQ_surjective) 1
    change q u = 1 at hu
    exact ⟨u, show φ (q u) = 1 by rw [hu, map_one]⟩

/-- A nontrivial nilpotent thickening of a smooth affine algebra contributes
a tangent direction that does not come from the smooth reduction. -/
theorem thickening_direction [Algebra.FormallySmooth ℂ C] (g : D →ₐ[ℂ] C)
    (hg : Function.Surjective g) (hn : RingHom.ker g.toRingHom ≤ nilradical D)
    (hne : RingHom.ker g.toRingHom ≠ ⊥) :
    ∃ (x : D →ₐ[ℂ] ℂ) (d : D →ₗ[ℂ] ℂ),
      (∀ a b, d (a*b) = x a * d b + x b * d a) ∧ ∃ u, g u = 0 ∧ d u = 1 := by
  let : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing ℂ D
  let J := RingHom.ker g.toRingHom
  have hnil : IsNilpotent J :=
    (Ideal.FG.isNilpotent_iff_le_nilradical (IsNoetherian.noetherian J)).mpr hn
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id ℂ C) g hg hnil
  have hs (c) : g (s c) = c := Algebra.FormallySmooth.liftOfSurjective_apply _ _ _ _ c
  obtain ⟨x, l, hl, u, hu⟩ := point_quotient J hne
  let r : D →ₗ[ℂ] J := LinearMap.codRestrict (J.restrictScalars ℂ)
    (LinearMap.id - s.toLinearMap.comp g.toLinearMap) (by
      intro a
      change a - s (g a) ∈ J
      exact RingHom.mem_ker.mpr (show g (a - s (g a)) = 0 by rw [map_sub, hs, sub_self]))
  have hx (b) : x (s (g b)) = x b := by
    have h := ((mem_nilradical.mp (hn (r b).property)).map x).eq_zero
    change x (b - s (g b)) = 0 at h
    exact (sub_eq_zero.mp ((map_sub x _ _).symm.trans h)).symm
  refine ⟨x, l.comp r, ?_, u, RingHom.mem_ker.mp u.property, ?_⟩
  · intro a b
    have h : r (a*b) = a • r b + s (g b) • r a := by
      apply Subtype.ext
      change a*b - s (g (a*b)) = a * (b - s (g b)) + s (g b) * (a - s (g a))
      rw [map_mul, map_mul]
      ring
    change l (r (a*b)) = x a * l (r b) + x b * l (r a)
    rw [h, map_add, hl, hl, hx]
  · have h : r u = u := by
      apply Subtype.ext
      change u.val - s (g u.val) = u.val
      rw [show g u.val = 0 from RingHom.mem_ker.mp u.property, map_zero, sub_zero]
    exact (congrArg l h).trans hu

end Point

section Fibre

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
  (f : B →ₐ[ℂ] A) (p : B →ₐ[ℂ] ℂ)

/-- The converse on one affine chart. There is no nonemptiness assumption
on the fibre and no surjectivity assumption on the tangent map. -/
theorem exact_reduced [Algebra.FiniteType ℂ A]
    [Algebra.FormallySmooth ℂ (A ⧸ (fibreIdeal f p).radical)]
    (h : MiddleExact f p) : (fibreIdeal f p).IsRadical := by
  let I := fibreIdeal f p
  let q := Ideal.Quotient.mkₐ ℂ I
  let g := Ideal.Quotient.factorₐ ℂ (show I ≤ I.radical from Ideal.le_radical)
  have hg : Function.Surjective g := Ideal.Quotient.factor_surjective (show I ≤ I.radical from Ideal.le_radical)
  have hq (a) : q a = 0 ↔ a ∈ I := Ideal.Quotient.eq_zero_iff_mem
  have hr (a) : g (q a) = 0 ↔ a ∈ I.radical := Ideal.Quotient.eq_zero_iff_mem
  have hn : RingHom.ker g.toRingHom ≤ nilradical (A ⧸ I) := by
    intro u hu
    obtain ⟨a, rfl⟩ := (show Function.Surjective q from Ideal.Quotient.mk_surjective) u
    obtain ⟨n, ha⟩ := (hr a).mp (RingHom.mem_ker.mp hu)
    exact mem_nilradical.mpr ⟨n, (map_pow q a n).symm.trans ((hq _).mpr ha)⟩
  have hker : RingHom.ker g.toRingHom = ⊥ := by
    by_contra hne
    obtain ⟨x, d, hd, u, hu, hd'⟩ := thickening_direction g hg hn hne
    have he (b) : q (f b) = algebraMap ℂ (A ⧸ I) (p b) := by
      rw [← q.commutes]
      exact sub_eq_zero.mp ((map_sub q _ _).symm.trans ((hq _).mpr (in_fibre f p b)))
    have hx : (x.comp q).comp f = p := by
      ext b
      change x (q (f b)) = p b
      rw [he, x.commutes]
      rfl
    have hv := (h (x.comp q) hx (d.comp q.toLinearMap) (fun a b ↦ by
      change d (q (a*b)) = x (q a) * d (q b) + x (q b) * d (q a)
      rw [map_mul, hd])).mp (fun b ↦ by
        change d (q (f b)) = 0
        rw [he, tangent_zero x d hd])
    obtain ⟨a, rfl⟩ := (show Function.Surjective q from Ideal.Quotient.mk_surjective) u
    exact one_ne_zero (hd'.symm.trans (hv a ((hr a).mp hu)))
  intro a ha
  apply (hq a).mp
  exact (Ideal.mem_bot.mp (hker ▸ (show q a ∈ RingHom.ker g.toRingHom from
    RingHom.mem_ker.mpr ((hr a).mpr ha))))

theorem tangent_criterion : TangentCriterion := by
  intro A B _ _ _ _ _ _ f p h
  exact ⟨reduced_exact f p, exact_reduced f p⟩


/-- Restrict the morphism on the source to a principal open. -/
def awayMap (a : A) : B →ₐ[ℂ] Localization.Away a :=
  (IsScalarTower.toAlgHom ℂ A (Localization.Away a)).comp f

theorem fibreIdeal_away (a : A) :
    fibreIdeal (awayMap f a) p =
      (fibreIdeal f p).map (algebraMap A (Localization.Away a)) := by
  unfold fibreIdeal
  rw [Ideal.map_map]
  rfl

/-- One can test the middle condition on an arbitrary finite principal
cover. The smoothness assumption is local on the reduced fibre. -/
theorem tangent_on_cover [Algebra.FiniteType ℂ A] (U : Finset A)
    (hU : Ideal.span (U : Set A) = ⊤)
    (hs : ∀ a ∈ U, Algebra.FormallySmooth ℂ
      (Localization.Away a ⧸ (fibreIdeal (awayMap f a) p).radical)) :
    (fibreIdeal f p).IsRadical ↔ ∀ a ∈ U, MiddleExact (awayMap f a) p := by
  constructor
  · intro h a _
    apply reduced_exact
    rw [fibreIdeal_away, ← Ideal.radical_eq_iff,
      ← IsLocalization.map_radical (.powers a), h.radical]
  · intro h
    apply Ideal.radical_eq_iff.mp
    have he (a : A) (ha : a ∈ U) :
        (fibreIdeal f p).radical.map (algebraMap A (Localization.Away a)) =
        (fibreIdeal f p).map (algebraMap A (Localization.Away a)) := by
      have := hs a ha
      rw [IsLocalization.map_radical (.powers a), ← fibreIdeal_away]
      exact (exact_reduced _ _ (h a ha)).radical
    calc
      _ = _ := IsLocalization.ideal_eq_iInf_under_map_away hU (fibreIdeal f p).radical
      _ = _ := by
        refine iInf_congr fun a ↦ iInf_congr fun ha ↦ ?_
        rw [he a ha]
      _ = _ := (IsLocalization.ideal_eq_iInf_under_map_away hU (fibreIdeal f p)).symm

end Fibre
end BMSZ.AC
