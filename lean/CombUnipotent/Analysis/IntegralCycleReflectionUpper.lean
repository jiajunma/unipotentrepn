import CombUnipotent.Analysis.IntegralCycleReflectionTable
import CombUnipotent.Analysis.IntegralCycleUpper

/-! # Agreement of the two geometric estimates on all layers and quotients -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS BMSZ.Orbit.MYD _root_.ILS
open scoped Classical Fibres

universe u
variable {H W : Type} [Group H] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {t : PolarOrbit.Cover H P} {xs : DualPart} {O : OrbitRanks W xs}
  (J : Indexed (dualCover t) O) {L : Type*} {τ : L → H} (hτ : Covers (dualCover t) τ)
  {η : H →* ℂ} (hη : Normal (dualCover t) η)

section Geometric
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {s : PolarOrbit.Cover G Q} {ι : Type u} [Fintype ι]
  [Algebra (Poly V) (MvPolynomial ι ℂ)] [Algebra (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)]
  {a : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ} {b : TargetMove (Poly V) (Poly W) H a}
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  (U : PolynomialActions s t β a b) (c : Polarized P Q xs α β)
  {M : Type u} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly V) M] [IsNoetherian (Poly V) M] {v : G → M →+ M}
  {d : Compatible s v}

include hη hτ

/-- On each source layer both predictions compute the associated cycle of
the same target theta module by Proposition 8.12. -/
theorem weak_upper (ha : d.Algebraic) (m : ℕ) :
    weak (dualCover t) O ((table J).upper U c d m) =
      forget ((J.table η).upper U c d m) := by
  rw [OrbitTable.upper,OrbitTable.upper,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro n _
  obtain ⟨hv,hf⟩ := lift_layer U c ha (formula J hτ) n
  have hm := (lift_layer U c ha (J.formula hη hτ) n).2
  rw [← hf,← hm]
  exact weak_marked J hτ hη hv

end Geometric

variable {A B D : Type u} [AddCommGroup A] [Module (Poly W) A]
  [AddCommGroup B] [Module (Poly W) B] [AddCommGroup D] [Module (Poly W) D]
  {x : L → A →+ A} {y : L → B →+ B} {z : L → D →+ D}

def classes (x : L → A →+ A) (y : L → B →+ B) (z : L → D →+ D)
    (p : (full (dualCover t) O).K) : LiftClasses :=
  LiftClasses.stabilizers (dualCover t) O ((associated J hτ).value x)
    ((associated J hτ).value y) ((associated J hτ).value z) p

/-- Exactly the comparison and rank data used for the first lift. The second
lift uses only the full order and the rank of the prediction. -/
def Comparison (w : LiftClasses) (v e : MarkedCycle) : Prop :=
  w.Upper ∧ 0 ≤ v ∧ v ≤ e ∧ w.weak w.integral = forget v ∧ w.weak w.predicted = forget e

theorem quotients (p : (full (dualCover t) O).K) (e : MarkedCycle)
    (hz : Valid (dualCover t) τ xs z) (hp : (associated J hτ).value z ≤ p)
    (he : ((J.reduced hη).associated hτ).value z ≤ e)
    (hr : weak (dualCover t) O p = forget e)
    (q : D →ₗ[Poly W] B) (hq : Function.Surjective q) (eq : ∀ l d, q (z l d) = y l (q d))
    (f : B →ₗ[Poly W] A) (hf : Function.Surjective f) (ef : ∀ l b, f (y l b) = x l (f b)) :
    Valid (dualCover t) τ xs x ∧
    Comparison (classes J hτ x y z p) (((J.reduced hη).associated hτ).value x) e := by
  have hv : (associated J hτ).valid z := hz
  have hm : ((J.reduced hη).associated hτ).valid z := hz
  obtain ⟨hy,hq'⟩ := Associated.of_surjection hv q hq eq
  obtain ⟨hx,hf'⟩ := Associated.of_surjection hy f hf ef
  obtain ⟨hy',hq''⟩ := Associated.of_surjection hm q hq eq
  obtain ⟨hx',hf''⟩ := Associated.of_surjection hy' f hf ef
  let _ := Module.compHom A (algebraMap ℂ (Poly W))
  let _ := IsScalarTower.of_compHom ℂ (Poly W) A
  exact ⟨hx,⟨hf',hq',hp⟩,((J.reduced hη).associated hτ).positive hx',
    hf''.trans (hq''.trans he),weak_marked J hτ hη hx,hr⟩

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer
