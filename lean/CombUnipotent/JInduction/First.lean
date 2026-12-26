import CombUnipotent.JInduction.Alternant
import CombUnipotent.JInduction.Block

/-! # First occurrence and the additive convolution of column characters -/

noncomputable section

namespace BMSZ.Counting.JInduction
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

/-- Vanishing below degree a and unit multiplicity at a. -/
def First (x : ℕ → ℕ) (a : ℕ) : Prop :=
  ∀ d, d ≤ a → x d = if d = a then 1 else 0

namespace First
variable {x y : ℕ → ℕ} {a b d : ℕ}

theorem at_degree (h : First x a) : x a = 1 := by simpa only [ite_true] using h a le_rfl

theorem lower (h : First x a) (hd : d < a) : x d = 0 :=
  (h _ hd.le).trans (ite_eq_right hd.ne)

theorem least (h : First x a) : IsLeast {d | x d ≠ 0} a :=
  ⟨by simp [h.at_degree], fun _ hd ↦ le_of_not_gt fun hl ↦ hd (h.lower hl)⟩

theorem convolve (hx : First x a) (hy : First y b) :
    First (fun d ↦ ∑ r : Fin (d+1), x r.val * y (d-r.val)) (a+b) := by
  intro d hd
  dsimp only
  by_cases he : d = a+b
  · subst d
    let k : Fin (a+b+1) := ⟨a,by omega⟩
    rw [ite_eq_left rfl, sum_eq_single_of_mem k (mem_univ k)]
    · rw [show k.val = a from rfl, Nat.add_sub_cancel_left, hx.at_degree, hy.at_degree, mul_one]
    · intro r _ hr
      have hn : r.val ≠ a := fun h ↦ hr (Fin.ext h)
      rcases lt_or_gt_of_ne hn with h|h
      · rw [hx.lower h, zero_mul]
      · rw [hy.lower (by omega), mul_zero]
  · rw [ite_eq_right he]
    refine sum_eq_zero fun r _ ↦ ?_
    by_cases hr : r.val < a
    · rw [hx.lower hr, zero_mul]
    · rw [hy.lower (by omega), mul_zero]

end First

variable {S : Source} {p : DualPart.Weyl.Pair}

def polyTest (S : Source) (d : ℕ) := inducedMultiplicity S.incl S.χ (poly S.K d)

theorem column_first (s : Bool) (h : ℕ) :
    First (fun d ↦ inducedMultiplicity (MonoidHom.id (SignedPerm (Fin h)))
      (Wreath.factor true s) (poly (Fin h) d)) (cost s h) := by
  intro d hd
  dsimp only
  rw [inducedMultiplicity_eq]
  change finrank ℂ (altSpace s h d) = _
  rcases hd.eq_or_lt with he|he
  · subst d
    rw [first_alt, ite_eq_left rfl]
  · rw [lower_alt he, ite_eq_right he.ne]

theorem zero_first : First (polyTest (Source.paired 0)) 0 := by
  intro d hd
  obtain rfl : d = 0 := by omega
  rw [ite_eq_left rfl]
  apply Nat.cast_injective (R := ℂ)
  rw [polyTest, mean_mult, Nat.cast_one]
  let G := Paired.H (Fin 0)
  have he (x : G) : x = 1 := Subtype.ext (Symbols.empty_signed x.val)
  let := Fintype.ofFinite G
  change mean (fun g : G ↦ (poly (Paired.Doubled (Fin 0)) 0).character g.val *
    Paired.eta g⁻¹) = 1
  have hη (g : G) : Paired.eta g = 1 := (congrArg Paired.eta (he g)).trans (map_one _)
  simp only [empty_poly, ite_true, hη, mul_one, mean_eq, sum_const, card_univ,
    nsmul_eq_mul, ← Nat.card_eq_fintype_card, inv_mul_cancel₀ (complex_card_ne_zero G)]

theorem Columns.first (hc : Columns S p) : First (polyTest S) (b p) := by
  induction hc with
  | start =>
    have he : b (⊥,⊥) = 0 := by
      have hm : moment ⊥ = 0 := by rw [row_moment (Symbols.empty_col 0).le]; simp
      rw [b, hm, (Symbols.empty_card _).mpr rfl]
    rw [he]
    exact zero_first
  | @step S p _ s h ih =>
    rw [b_raise]
    intro d hd
    have he := ih.convolve (column_first s h) d hd
    exact (poly_induced S.incl (MonoidHom.id _) S.χ (Wreath.factor true s) d).trans he

variable {I : Type} [Fintype I]

theorem poly_reletter (S : Source) (e : S.K ≃ I) (d : ℕ) :
    polyTest S d = polyTest (reletter S e) d := by
  apply Nat.cast_injective (R := ℂ)
  rw [polyTest, polyTest, mean_mult, mean_mult]
  refine congrArg (mean (G := S.G)) (funext fun g ↦ ?_)
  exact congrArg (· * S.χ g⁻¹) (renamed_poly e d (S.incl g)).symm

theorem poly_resolution (I : Type) [Fintype I] (d : ℕ) (i : Indices I) :
    polyTest (source (pair i)) d = ∑ j, (signed I).mult (poly I d) j * matrix i j := by
  let S := source (pair i)
  let e := letters I i
  rw [poly_reletter _ e]
  refine (test_decomposition (reletter S e) (poly I d)).trans ?_
  exact sum_congr rfl fun j _ ↦ congrArg (_ * ·) (reletter_test S e (pair j)).symm

theorem signed_first (I : Type) [Fintype I] (i : Indices I) :
    First (fun d ↦ (signed I).mult (poly I d) i) (b (pair i)) := by
  intro d hd
  refine Eq.trans (extract (fun j ↦ b (pair j)) _ _ _ (poly_resolution I d)
    matrix_diag matrix_up i ?_) ((built _).first d hd)
  exact fun j hj ↦ (built _).first.lower (hd.trans_lt hj)

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Multiplicity in the full space of homogeneous forms, restricted along φ. -/
def occurrence (φ : G →* SignedPerm I) (ρ : Representation ℂ G V) (d : ℕ) :=
  finrank ℂ (ρ.IntertwiningMap ((poly I d).comp φ))

theorem occurrence_avg [Finite G] [FiniteDimensional ℂ V]
    (φ : G →* SignedPerm I) (ρ : Representation ℂ G V) (d : ℕ) :
    (occurrence φ ρ d : ℂ) =
      mean (fun g ↦ (poly I d).character (φ g) * ρ.character g⁻¹) :=
  mean_hom ρ ((poly I d).comp φ)

/-- The b-invariant of each signed irreducible, with the multiplicity at the minimum. -/
theorem label_first {a c : ℕ} (e : Fin a ⊕ Fin c ≃ I) (p : Nat.Partition a) (q : Nat.Partition c) :
    First (occurrence (MonoidHom.id _) (label e p q)) (b (target p q)) := by
  obtain ⟨i,hi,he⟩ := index_label e p q
  rw [← hi]
  intro d hd
  refine Eq.trans ?_ (signed_first I i d hd)
  apply Nat.cast_injective (R := ℂ)
  rw [occurrence_avg, he]
  exact (mean_hom ((signed I).action i) (poly I d)).symm

end BMSZ.Counting.JInduction
