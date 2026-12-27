import CombUnipotent.Analysis.CartanJacobianSection
import CombUnipotent.Analysis.DefiningCartanInvariance

/-!
# Extending a single regular spectrum to all radial coordinates

Coincidence of two defining weights at a regular point forces coincidence
as functions. This includes the repeated weights in quaternionic models.
-/

noncomputable section
namespace BMSZ.Analysis.Polar

open RootDensity Real ClassicalSpace

variable {R : Signature} {t : Coord R.rank}

theorem coord_ne (ht : t ∉ walls R) (i : Fin R.rank) : t i ≠ 0 :=
  fun h ↦ ht (.inr (Set.mem_iUnion.mpr ⟨i,h⟩))

theorem abs_ne_aux (ht : t ∉ walls R) {i j : Fin R.rank} (hij : i < j) :
    |t i| ≠ |t j| := by
  have hp : 0 < R.pair := by cases e : R.kind <;> simp [Signature.pair,e]
  have h (b : Bool) : R.rootVal t ⟨i,.inl ⟨⟨j,Finset.mem_Ioi.mpr hij⟩,b,⟨0,hp⟩⟩⟩ ≠ 0 :=
    fun he ↦ ht (.inl (Set.mem_iUnion.mpr ⟨_,he⟩))
  intro he
  rcases abs_eq_abs.mp he with h'|h'
  · exact h false (show t i - t j = 0 by rw [h',sub_self])
  · exact h true (show t i + t j = 0 by rw [h',neg_add_cancel])

theorem abs_injective (ht : t ∉ walls R) : Function.Injective (fun i ↦ |t i|) := by
  intro i j h
  rcases lt_trichotomy i j with h'|h'|h'
  · exact False.elim (abs_ne_aux ht h' h)
  · exact h'
  · exact False.elim (abs_ne_aux ht h' h.symm)

variable {c z : ℕ}
abbrev Slots (R : Signature) := Weights.Axes R.rank R.copies R.zeroWeights

def opposite : Weights.Axes R.rank c z → Weights.Axes R.rank c z
  | .inl (i,j,b) => .inl (i,j,!b)
  | .inr k => .inr k

theorem axis_opposite (t : Coord R.rank) (a : Weights.Axes R.rank c z) :
    Weights.axis t (opposite (R := R) a) = -Weights.axis t a := by
  rcases a with ⟨i,j,(_|_)⟩|k <;> simp [opposite,Weights.axis,Weights.pm]

theorem axis_eq (ht : t ∉ walls R) {a b : Weights.Axes R.rank c z}
    (h : Weights.axis t a = Weights.axis t b) (u : Coord R.rank) :
    Weights.axis u a = Weights.axis u b := by
  rcases a with ⟨i,j,d⟩|k <;> rcases b with ⟨l,m,e⟩|p
  · have hi : i = l := abs_injective ht (by
      simpa [Weights.axis,Weights.pm,apply_ite (fun a : ℝ ↦ |a|)] using congrArg abs h)
    subst l
    have hd : d = e := by
      cases d <;> cases e <;> simp [Weights.axis,Weights.pm] at h ⊢ <;>
        exact coord_ne ht i (by linarith)
    rw [hd]
    rfl
  · cases d <;> simp [Weights.axis,Weights.pm,coord_ne ht i] at h
  · symm at h
    cases e <;> simp [Weights.axis,Weights.pm,coord_ne ht l] at h
  · rfl

theorem axis_add (t u : Coord R.rank) (a : Weights.Axes R.rank c z) :
    Weights.axis (t + u) a = Weights.axis t a + Weights.axis u a := by
  rcases a with ⟨i,j,(_|_)⟩|k <;> simp [Weights.axis,Weights.pm,add_comm]

theorem axis_neg (t : Coord R.rank) (a : Weights.Axes R.rank c z) :
    Weights.axis (-t) a = -Weights.axis t a := by
  rcases a with ⟨i,j,(_|_)⟩|k <;> simp [Weights.axis,Weights.pm]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {n : ℕ}

/-- Transport an eigenvalue through a map constant on each old
eigenspace, without selecting a preferred basis inside repeated blocks. -/
theorem transport_eigen (b : Module.Basis (Fin n) ℂ V) (A D : V →ₗ[ℂ] V)
    (r s : Fin n → ℂ) (ha : ∀ i, A (b i) = r i • b i)
    (hd : ∀ i, D (b i) = s i • b i)
    {p q : ℂ} (hs : ∀ i, p = r i → q = s i)
    {x : V} (hx : A x = p • x) : D x = q • x := by
  have hc (i : Fin n) : (b.coord i).comp A = r i • b.coord i := by
    apply b.ext
    intro j
    rw [LinearMap.comp_apply,ha,map_smul,LinearMap.smul_apply]
    by_cases h : i = j
    · rw [h]
    · simp [Module.Basis.coord_apply,h]
  conv_lhs => rw [← b.sum_repr x]
  conv_rhs => rw [← b.sum_repr x]
  rw [map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul,hd,smul_comm]
  by_cases hi : b.repr x i = 0
  · simp [hi]
  have he := DFunLike.congr_fun (hc i) x
  rw [LinearMap.comp_apply,hx,map_smul,LinearMap.smul_apply,
    Module.Basis.coord_apply,smul_eq_mul,smul_eq_mul] at he
  rw [hs i (mul_right_cancel₀ hi he)]

end BMSZ.Analysis.Polar
