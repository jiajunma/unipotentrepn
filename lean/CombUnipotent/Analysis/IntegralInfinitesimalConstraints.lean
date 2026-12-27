import CombUnipotent.Analysis.IntegralInfinitesimalReduced
import CombUnipotent.Analysis.IntegralFibreEmpty

/-! # Infinitesimal stabilizers of the fixed-point ideals -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Infinitesimal
open Module LinearMap BMSZ.Orbit MvPolynomial

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {T B : Module.End ℂ V}
  {xs : DualPart}

/-- If the field is tangent at a single point of the locus, it preserves the ideal.
This holds for the full rank locus and for any fixed point. -/
def Preserved (I : Ideal (Poly V)) : Prop :=
  ∀ T q : Module.End ℂ V, (∀ p ∈ I, ev T p = 0) →
    (∀ p ∈ I, ev T (field q p) = 0) → Jacobian.Stable I (field q)

theorem preserved_rank [FiniteDimensional ℂ V] (xs : DualPart) :
    Preserved (rankIdeal (Set.univ : Set (Module.End ℂ V)) xs) :=
  fun _ q _ _ ↦ field_stable q

theorem at_point {T U : Module.End ℂ V}
    (h : ∀ p ∈ RingHom.ker (ev T), ev U p = 0) : U = T :=
  OrbitFibre.fibre_point h

theorem preserved_point (T : Module.End ℂ V) : Preserved (RingHom.ker (ev T)) := by
  intro U q h he p hp
  rw [at_point h] at he
  exact RingHom.mem_ker.mpr (he p hp)

theorem stable_sup {R : Type*} [CommRing R] [Algebra ℂ R]
    {I J : Ideal R} {D : Derivation ℂ R R}
    (hi : Jacobian.Stable I D) (hj : Jacobian.Stable J D) : Jacobian.Stable (I ⊔ J) D := by
  intro r hr
  obtain ⟨i,hI,j,hJ,rfl⟩ := Submodule.mem_sup.mp hr
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,hi i hI,_,hj j hJ,rfl⟩

theorem restrict_probe {ι : Type*} {I J : Ideal (MvPolynomial ι ℂ)} (h : I ≤ J)
    {z : ι → ℂ} {L : Module.Dual ℂ (MvPolynomial ι ℂ)}
    (hL : L ∈ Jacobian.ann J z) : L ∈ Jacobian.ann I z :=
  Jacobian.ann_iff.mpr (fun f hf ↦ Jacobian.ann_iff.mp hL f ((sup_le_sup_right h _) hf))

variable {W ι : Type*} [AddCommGroup W] [Module ℂ W]
  [Fintype ι] (a : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)) (b : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V))
  {x v : ι → ℂ} {L : MvPolynomial ι ℂ → ℂ}

theorem restrict_field {I : Ideal (Poly V)} {J : Ideal (MvPolynomial ι ℂ)}
    (hp : Preserved I) (hj : I.map (pullback a b) ≤ J)
    (hm : J ≤ Jacobian.maxAt x) {A : Module.Dual ℂ (MvPolynomial ι ℂ)}
    (hA : A ∈ Jacobian.ann J x) (F : Module.End ℂ (ι → ℂ)) (q : Module.End ℂ V)
    (hx : F x = Jacobian.coords x A)
    (h : ∀ z, (b (F z)).comp (a z) + (b z).comp (a (F z)) =
      q * ((b z).comp (a z)) - ((b z).comp (a z)) * q) :
    Jacobian.Stable (I.map (pullback a b)) (linearField F) := by
  apply stable_map _ _ (pullback_commutes a b F q h)
  apply hp _ q (pullback_zero (hj.trans hm))
  intro p hpi
  have he := pullback_eval a b (field q p) x
  rw [aeval_eq_eval,← pullback_commutes a b F q h] at he
  have ht := linearField_jet F x
  rw [hx] at ht
  have hjp := hj (Ideal.mem_map_of_mem _ hpi)
  rw [← he]
  exact (congrFun (ht.ext (jet_ann hA)) (pullback a b p)).trans
    (by simp only [Jacobian.offset_zero (hm hjp)]
        exact Jacobian.ann_iff.mp hA _ (Ideal.mem_sup_left hjp))

end BMSZ.Analysis.SectionTen.Moment.Infinitesimal
