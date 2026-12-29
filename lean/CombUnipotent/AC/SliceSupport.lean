import CombUnipotent.AC.SlicePoints
import CombUnipotent.AC.SliceDescent
import CombUnipotent.AC.Ideal

/-! # Closed support of a module on the slice -/

noncomputable section
namespace BMSZ.AC.Symbols
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment Fock
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X : Type} [AddCommGroup X] [Module ℂ X] {M : HC s X} {F : Layers V X}

variable {N : Type} [AddCommGroup N] [Module (Poly V) N] {xs : DualPart}

/-- The closed points of the support of a finite module, in the
ambient polynomial presentation. The equations make sense even
before imposing finiteness. -/
def support (Q : ClassicalSpace V) (N : Type) [AddCommGroup N] [Module (Poly V) N] :
    Set (Module.End ℂ V) :=
  {x | x ∈ Q.p ∧ ∀ p ∈ Module.annihilator (Poly V) N, ev x p = 0}

/-- This is the actual support defined using localization. No point
outside the slice can occur. -/
theorem mem_support [Module.Finite (Poly V) N] (hs : Mixed.OnSlice Q N)
    (x : Module.End ℂ V) :
    x ∈ support Q N ↔ Analysis.SectionTen.Moment.point x ∈ Module.support (Poly V) N := by
  rw [Module.mem_support_iff_of_finite]
  refine ⟨fun h p hp ↦ h.2 p hp,fun h ↦ ⟨?_,fun p hp ↦ h hp⟩⟩
  apply (Submodule.Quotient.mk_eq_zero Q.p).mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  let u : Coordinate V := l.comp Q.p.mkQ
  have he : ev x (MvPolynomial.X u) = 0 := h (hs _ (by
    intro y hy
    rw [ev,MvPolynomial.eval_X]
    exact (congrArg l ((Submodule.Quotient.mk_eq_zero Q.p).mpr hy)).trans (map_zero l)))
  rw [ev,MvPolynomial.eval_X] at he
  exact he

theorem mem_slice_support [Module (Affine.RingOf Q) N]
    [IsScalarTower (Poly V) (Affine.RingOf Q) N] [Module.Finite (Affine.RingOf Q) N]
    (x : Q.p) :
    x.val ∈ support Q N ↔
      (⟨RingHom.ker (Affine.evaluate x).toRingHom,RingHom.ker_isPrime _⟩ :
        PrimeSpectrum (Affine.RingOf Q)) ∈ Module.support (Affine.RingOf Q) N := by
  rw [Module.mem_support_iff_of_finite]
  constructor
  · intro h a ha
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (Affine.vanish Q) a
    have hp : p ∈ Module.annihilator (Poly V) N := by
      rw [← Affine.annihilator (Q := Q)]
      exact ha
    exact h.2 _ hp
  intro h
  refine ⟨x.prop,fun p hp ↦ ?_⟩
  rw [← Affine.annihilator (Q := Q)] at hp
  exact h hp

theorem support_of_power {n : ℕ} (h : power N (sliceIdeal Q xs) n = ⊥) :
    support Q N ⊆ shapeClosure Q xs := by
  intro x hx
  apply slice_zero
  intro p hp
  have he := hx.2 _ (Cycle.power_iff.mp h (Ideal.pow_mem_pow hp n))
  rw [map_pow] at he
  exact IsNilpotent.eq_zero ⟨n,he⟩

/-- The Nullstellensatz on a finite type complex algebra. -/
theorem radical {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    {I J : Ideal A}
    (h : ∀ e : A →ₐ[ℂ] ℂ, (∀ a ∈ J, e a = 0) → ∀ a ∈ I, e a = 0) :
    I ≤ J.radical := by
  let : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := ℂ)
  rw [J.radical_eq_jacobson]
  apply le_sInf
  rintro m ⟨hm,hm'⟩
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  let : Module.Finite ℂ (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℂ _
  let φ : (A ⧸ m) →ₐ[ℂ] ℂ := IsAlgClosed.lift
  let e := φ.comp (Ideal.Quotient.mkₐ ℂ m)
  have he (a : A) : e a = 0 ↔ a ∈ m := by
    change φ (Ideal.Quotient.mk m a) = 0 ↔ _
    rw [map_eq_zero_iff φ φ.injective,Ideal.Quotient.eq_zero_iff_mem]
  exact fun a ha ↦ (he a).mp (h e (fun b hb ↦ (he b).mpr (hm hb)) a ha)

variable [FiniteDimensional ℂ V] [Module ℂ N] [IsScalarTower ℂ (Poly V) N]

theorem power_of_support (hs : Mixed.OnSlice Q N) (h : support Q N ⊆ shapeClosure Q xs) :
    ∃ n, power N (sliceIdeal Q xs) n = ⊥ := by
  obtain ⟨m,t,u,_⟩ := Affine.descends hs
  have := Affine.finite_type Q
  let : IsNoetherianRing (Affine.RingOf Q) := Algebra.FiniteType.isNoetherianRing ℂ _
  let I := (sliceIdeal Q xs).map (Affine.restrict Q).toRingHom
  have hi : I ≤ (Module.annihilator (Affine.RingOf Q) N).radical := by
    apply radical
    intro e he
    obtain ⟨x,rfl⟩ := (Affine.points Q).surjective e
    have hx : x.val ∈ support Q N := by
      refine ⟨x.prop,fun p hp ↦ ?_⟩
      rw [← Affine.annihilator (Q := Q)] at hp
      exact he _ hp
    change I ≤ RingHom.ker (Affine.evaluate x).toRingHom
    apply Ideal.map_le_iff_le_comap.mpr
    intro p hp
    exact hp _ x.prop (h hx)
  obtain ⟨n,hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hi (Ideal.fg_of_isNoetherianRing I)
  exact ⟨n,(Affine.power_iff (Q := Q) _ n).mp (Cycle.power_iff.mpr hn)⟩

/-- All shapes, including empty loci. No assumption that the ambient
polynomial algebra with redundant variables is Noetherian. -/
theorem support_iff (hs : Mixed.OnSlice Q N) :
    support Q N ⊆ shapeClosure Q xs ↔ ∃ n, power N (sliceIdeal Q xs) n = ⊥ :=
  ⟨power_of_support hs,fun ⟨_,h⟩ ↦ support_of_power h⟩

end BMSZ.AC.Symbols
