import CombUnipotent.Analysis.IntegralPolarAverage

/-! # Averaged projections under restrictions of polynomial representations -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre
open Module MvPolynomial BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit Regular
open scoped Classical TensorProduct

universe u
variable {V G E F T : Type*} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup T] [Module ℂ T] {Q : ClassicalSpace V} {s : Cover G Q}
  {f : G → E} {h : G → F}

variable {L : Type*} [Group L] {i : L →* G} {D : G →* Module.End ℂ E}
  {U : Submodule ℂ E} {p : Module.End ℂ E}

def Algebraic (s : Cover G Q) (D : G →* Module.End ℂ E) : Prop :=
  ∀ x, MatrixMap s (fun g ↦ D g x)

def Retraction (U : Submodule ℂ E) (p : Module.End ℂ E) : Prop :=
  (∀ x, p x ∈ U) ∧ (∀ x ∈ U, p x = x)

def conjugation (D : G →* Module.End ℂ E) (g : G) : Module.End ℂ (Module.End ℂ E) :=
  (LinearMap.llcomp ℂ E E E (D g)).comp ((LinearMap.llcomp ℂ E E E).flip (D g⁻¹))

theorem conjugation_apply (g : G) (p : Module.End ℂ E) (x : E) :
    conjugation D g p x = D g (p (D g⁻¹ x)) := rfl

theorem conjugation_mul (g h : G) :
    conjugation D (g*h) p = conjugation D g (conjugation D h p) := by
  ext x
  simp only [conjugation_apply,mul_inv_rev,map_mul,mul_apply_eq_comp]

theorem Retraction.exists (U : Submodule ℂ E) : ∃ p, Retraction U p := by
  obtain ⟨U',hu⟩ := U.exists_isCompl
  exact ⟨U.subtype.comp (U.projectionOnto U' hu),
    fun x ↦ (U.projectionOnto U' hu x).prop,
    fun x hx ↦ congrArg U.subtype (Submodule.projectionOnto_apply_left hu ⟨x,hx⟩)⟩

theorem Retraction.conjugate (hp : Retraction U p) (hu : Invariant (D.comp i) U)
    (l : L) : Retraction U (conjugation D (i l) p) := by
  refine ⟨fun x ↦ hu l _ (hp.1 _),fun x hx ↦ ?_⟩
  have hh : D (i l⁻¹) x ∈ U := hu l⁻¹ x hx
  rw [conjugation_apply,← map_inv i,hp.2 _ hh,map_inv,
    ← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one]
  rfl

section
variable [FiniteDimensional ℂ E]

theorem Algebraic.matrix (hD : Algebraic s D) : MatrixMap s D := by
  let b := Module.finBasis ℂ E
  have he (g : G) : D g = ∑ i, LinearMap.smulRightₗ (b.coord i) (D g (b i)) := by
    ext x
    rw [LinearMap.sum_apply]
    change D g x = ∑ i, b.repr x i • D g (b i)
    simp only [← map_smul,← map_sum,b.sum_repr]
  rw [show (D : G → Module.End ℂ E) = _ from funext he]
  exact MatrixMap.sum _ fun i ↦ (hD _).post _

theorem Algebraic.conjugate [FiniteDimensional ℂ V] (hD : Algebraic s D)
    {p : G → Module.End ℂ E} (hp : MatrixMap s p) :
    MatrixMap s (fun g ↦ conjugation D g (p g)) :=
  MatrixMap.pair (LinearMap.llcomp ℂ E E E) hD.matrix
    (MatrixMap.pair (LinearMap.llcomp ℂ E E E) hp hD.matrix.inv)

end

def Projectable (s : Cover G Q) (i : L →* G) : Prop :=
  ∀ {E : Type u} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {D : G →* Module.End ℂ E}, Algebraic s D →
    ∀ U : Submodule ℂ E, Invariant (D.comp i) U →
      ∃ F : G → Module.End ℂ E, MatrixMap s F ∧ (∀ g, Retraction U (F g)) ∧
        ∀ (l : L) g, F (i l * g) = conjugation D (i l) (F g)

variable [FiniteDimensional ℂ V]

theorem projectable (s : Cover G Q) : Projectable.{u} s (MonoidHom.id G) := by
  intro E _ _ _ D hD U hu
  obtain ⟨p,hp⟩ := Retraction.exists U
  refine ⟨fun g ↦ conjugation D g p,?_,?_,?_⟩
  · exact hD.conjugate (MatrixMap.constant p)
  · intro g
    exact hp.conjugate (D := D) (i := MonoidHom.id G) hu g
  · intro l g
    exact conjugation_mul (D := D) (p := p) l g

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre
