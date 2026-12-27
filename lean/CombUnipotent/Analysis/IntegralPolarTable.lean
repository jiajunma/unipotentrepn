import CombUnipotent.Analysis.IntegralPolarNoetherian

/-! # Orbit representatives and the cycle formula on the first layer -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
open Module BMSZ.Orbit MvPolynomial BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

universe u w
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  {Q : ClassicalSpace V} {xs : DualPart} {s : Cover G Q}
  {M : Type u} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  {v : G → M →+ M} {d : Compatible s v}
  {I : Ideal (Poly V)} {S : Submodule (Poly V) M}

variable {C : Type*} [AddCommGroup C] [FiniteDimensional ℂ V]

/-- The representative system and the class maps used to read stabilizer modules. -/
structure OrbitTable (s : Cover G Q) (xs : DualPart) (C : Type*) [AddCommGroup C] where
  n : ℕ
  x : Fin n → Module.End ℂ V
  in_slice : ∀ j, x j ∈ Q.p
  columns : ∀ j, HasColumns (x j) xs
  K : Fin n → Type w
  incl : ∀ j, K j → G
  fixes : ∀ j l, (s.rep (incl j l)).conj (x j) = x j
  weight : ∀ j, ClassOf.{u} (K j) C

namespace OrbitTable

variable (R : OrbitTable.{u,w} s xs C)

omit [FiniteDimensional ℂ V] in
theorem inverse_fixes (j : Fin R.n) (l : R.K j) :
    ((dualCover s).rep (R.incl j l)⁻¹).conj (R.x j) = R.x j := by
  change (s.rep (R.incl j l)⁻¹).conj (R.x j) = R.x j
  rw [map_inv]
  exact (s.rep (R.incl j l)).conj.symm_apply_eq.mpr (R.fixes j l).symm

def atPoint (d : Compatible (dualCover s) v) (j : Fin R.n) : C :=
  (R.weight j).value fun l y ↦ d.fibre (R.inverse_fixes j l) y

omit [FiniteDimensional ℂ V] in
theorem atPoint_first (d : Compatible (dualCover s) v) (h : Preserves v (output Q xs))
    (j : Fin R.n) : R.atPoint (d.layer h 0) j = R.atPoint d j := by
  have hs : output Q xs ≤ (point (R.x j)).asIdeal := fun p hp ↦ RingHom.mem_ker.mpr
    (hp _ (R.in_slice j) (fun n ↦ (R.columns j n).le))
  apply (R.weight j).equiv ((firstFibre M hs).restrictScalars ℂ)
  intro l y
  obtain ⟨z,rfl⟩ := (multiple _ _).mkQ_surjective y
  obtain ⟨w,rfl⟩ := (multiple _ _).mkQ_surjective z
  rfl

variable [PartialOrder C]

/-- Cycle conventions on the target. The point formula is required only on
modules annihilated by the orbit ideal, independently of the theta lift. -/
structure Formula (R : OrbitTable.{u,w} s xs C) (E : Associated.{u} (Poly V) G C) : Prop where
  coherent : ∀ {N : Type u} [AddCommGroup N] [Module (Poly V) N] [Module ℂ N]
    [IsScalarTower ℂ (Poly V) N] [Module.Finite (Poly V) N] [IsNoetherian (Poly V) N]
    {u : G → N →+ N} (d : Compatible (dualCover s) u),
    d.Algebraic → (∃ m, power N (output Q xs) m = ⊥) → E.valid u
  fibre : ∀ {N : Type u} [AddCommGroup N] [Module (Poly V) N] [Module ℂ N]
    [IsScalarTower ℂ (Poly V) N] [Module.Finite (Poly V) N]
    {u : G → N →+ N} (d : Compatible (dualCover s) u),
    d.Algebraic → E.valid u → output Q xs ≤ Module.annihilator (Poly V) N →
      E.value u = ∑ j, R.atPoint d j

variable [IsOrderedAddMonoid C] [IsNoetherian (Poly V) M]
  {E : Associated.{u} (Poly V) G C} {R}

omit [FiniteDimensional ℂ V] in
theorem Formula.layers (h : R.Formula E) {d : Compatible (dualCover s) v}
    (ha : d.Algebraic) (hv : E.valid v) (hs : Preserves v (output Q xs))
    (n : ℕ) : E.value (hs.action n) = ∑ j, R.atPoint (d.layer hs n) j := by
  have : Module.Finite (Poly V) (power M (output Q xs) n) :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  exact h.fibre _ (ha.layer hs n) (Associated.valid_layer hv hs n) (layer_killed _ _ _)

theorem Formula.collapse (h : R.Formula E) {d : Compatible (dualCover s) v}
    (ha : d.Algebraic) {m : ℕ} (hm : power M (output Q xs) m = ⊥)
    (hz : ∀ j : Fin R.n, ∀ n, Subsingleton
      (Fibre (Layer M (output Q xs) (n+1)) (R.x j))) :
    E.valid v ∧ E.value v = ∑ j, R.atPoint d j := by
  have hv := h.coherent d ha ⟨m,hm⟩
  have hs : Preserves v (output Q xs) := fun g p hp ↦
    ⟨_,rankIdeal_stable ((dualCover s).rep g⁻¹)
      (fun _ h ↦ Q.conj_mem_p ((dualCover s).compact _) h) p hp,d.semi g p⟩
  have hh : power M (output Q xs) (m+1) = ⊥ := eq_bot_iff.mpr ((power_le _ _ _).trans hm.le)
  refine ⟨hv,?_⟩
  rw [Associated.powers hv hs (m+1) hh,Finset.sum_eq_single 0]
  · rw [h.layers ha hv hs]
    exact Finset.sum_congr rfl fun j _ ↦ R.atPoint_first d hs j
  · intro n _ hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [h.layers ha hv hs]
    apply Finset.sum_eq_zero
    intro j _
    have := hz j k
    exact (R.weight j).zero _
  simp

end OrbitTable

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
