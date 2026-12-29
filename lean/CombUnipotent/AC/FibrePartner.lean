import CombUnipotent.AC.FibreKernel

/-! # Equivariance of the fibre transport on the kernel quotient -/

noncomputable section
namespace BMSZ.AC.Joint
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {s : Cover G Q} {t : Cover H P}
  {xs ys : DualPart}

variable {M : Type} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly V) M] {v : G → M →+ M} {d : Compatible s v}
  {y : Module.End ℂ V} {u : G}
  {i : (orbitRanks Q ys).points} {j : (orbitRanks P xs).points}
  {f f' : W →ₗ[ℂ] V} {A : Generator s ys}

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem partner_conj (h : Sends s t f f' u 1) {a : G} {k : H} (ha : s.Matches t f a k) :
    s.Matches t f' (u*a*u⁻¹) k := by
  have v : Sends s t f f a k := ha
  have e := (h.mul v).mul h.inverse
  rw [inv_one,one_mul,mul_one] at e
  exact e

abbrev overPoint (d : Compatible s v) (t : Cover H P) (f : W →ₗ[ℂ] V) :=
  Fibre M (P.momentRight Q f) ⧸ moving (d.joint t f)

abbrev pointClass (d : Compatible s v) (t : Cover H P) (f : W →ₗ[ℂ] V) (x : M) :=
  (moving (d.joint t f)).mkQ (project M (P.momentRight Q f) x)

omit [FiniteDimensional ℂ V] in
theorem pointClass_surjective (d : Compatible s v) (t : Cover H P) (f : W →ₗ[ℂ] V) :
    Function.Surjective (pointClass d t f) :=
  (moving (d.joint t f)).mkQ_surjective.comp
    (multiple M (point (P.momentRight Q f)).asIdeal).mkQ_surjective

/-- Check the comparison for any partner realizing the orbit-table action,
including the arbitrary choice made in the table definition. -/
theorem over_equivariant (d : Compatible s v)
    (h : Sends s t f f' u 1) (hf : f' ∈ incident P Q A.base j)
    (hp : Partners s t A.base j f')
    {e : Fibre M (P.momentRight Q f) ≃ₗ[ℂ] A.space}
    (he : FibreMove v A u (P.momentRight Q f) e)
    {E : overPoint d t f ≃ₗ[ℂ] Space A.action f'}
    (hE : ∀ y, E ((moving (d.joint t f)).mkQ y) = quot A.action f' (e y))
    (k : At t j) {a : G} (ha : s.Matches t f a k.val)
    (p : Module.End ℂ (overPoint d t f))
    (hp' : ∀ x, p (pointClass d t f x) =
      (t.vacuum k.val * s.vacuum a) • pointClass d t f (v a x))
    (x : overPoint d t f) : E (p x) = action A.action hp k (E x) := by
  obtain ⟨y,rfl⟩ := pointClass_surjective d t f x
  have hb := partner_conj h ha
  let b : At s A.base := ⟨_,source_mem hf hb⟩
  have heq : b.val*u = u*a := inv_mul_cancel_right _ _
  rw [hp',map_smul,pointClass,pointClass,hE,hE,he a b heq,
    action_apply A.action hp k b hb,vacuum_eq s heq]

end BMSZ.AC.Joint
