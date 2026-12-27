import CombUnipotent.Specht.CartanCoordinatesQuotient

/-!
# The two split colours via conjugation of real diagonal sign matrices

Real split signs embed in coordinates by assigning the same unit to both
members of a pair. We compute conjugation on this subgroup inside the matrix
normalizer and compare the induced pullback with the component-character action.
-/

noncomputable section
namespace BMSZ.Counting.Wreath.TypeD.Lines
open Equiv SignedPerm Paired Roots
open scoped Classical ComplexConjugate

variable {t s r c d : ℕ} {K : Type}

/-- Include the split signs, leaving the compact and complex blocks unchanged. -/
def splitSigns (t s r : ℕ) (x : K → ℤˣ) : LinesOf t s r K → ℂ
  | (.inr (.inr k),_) => ((x k : ℤ) : ℂ)
  | _ => 1

theorem splitSigns_torus (t s r : ℕ) (x : K → ℤˣ) : Torus (splitSigns t s r x) := by
  constructor
  · rintro ⟨i|(a|k),b⟩
    · simp [splitSigns]
    · simp [splitSigns]
    · rcases Int.units_eq_one_or (x k) with h|h <;> norm_num [splitSigns,h]
  · rintro ⟨i|(a|k),b⟩ <;>
      simp [splitSigns,bar,onLines_apply,realAction,complexPair,compact]

theorem splitSigns_injective : Function.Injective (splitSigns t s r (K := K)) := by
  intro x y h
  funext k
  apply Units.ext
  have he := congrFun h (.inr (.inr k),false)
  exact_mod_cast (show ((x k : ℤ) : ℂ) = ((y k : ℤ) : ℂ) from he)

variable [DecidableEq K] [Fintype K]

omit [DecidableEq K] in
theorem splitSigns_pullback (u : realWeyl t s r K) (x : K → ℤˣ) :
    splitSigns t s r x ∘ weight t s r K u =
    splitSigns t s r (fun i ↦ x (u.val.2.2.π i)) := by
  funext j
  change splitSigns t s r x (onLines (normalMap t s r _ u.val) j) = _
  rcases j with ⟨i|(a|k),b⟩ <;> rfl

/-- The matrix identity for conjugation by an inverse representative.
The inverse is prescribed by the row-vector convention of the projection. -/
theorem conjugate_split (a : matrixGroup t s r K) (x : K → ℤˣ) :
    a.val.inv * Matrix.diagonal (splitSigns t s r x) * a.val.val =
    Matrix.diagonal
      (splitSigns t s r (fun i ↦ x ((projection t s r K a).val.2.2.π i))) := by
  obtain ⟨z,hz,he⟩ := (has_rowSupport a).inv
  change a.val.inv = matrix (weight t s r K (projection t s r K a)) z at he
  have h : a.val.inv * Matrix.diagonal (splitSigns t s r x) =
      Matrix.diagonal
        (splitSigns t s r (fun i ↦ x ((projection t s r K a).val.2.2.π i))) * a.val.inv := by
    rw [he,intertwine_iff hz.1,splitSigns_pullback]
  rw [h,mul_assoc,Units.inv_val,mul_one]

theorem conjugate_character (a : matrixGroup t s r K) (χ : ComponentChar K)
    {x y : K → ℤˣ}
    (h : a.val.inv * Matrix.diagonal (splitSigns t s r x) * a.val.val =
      Matrix.diagonal (splitSigns t s r y)) :
    cross (projection t s r K a).val.2.2 χ x = χ y := by
  rw [conjugate_split] at h
  have he : (fun i ↦ x ((projection t s r K a).val.2.2.π i)) = y :=
    splitSigns_injective (Matrix.diagonal_injective h)
  exact congrArg χ he

/-- The stabilizing condition on a representative is equivalent to fixing
the component character under the projected action. -/
theorem projected_character (a : matrixGroup t s r (Fin c ⊕ Fin d)) :
    PreservesSelected a.val.val ↔
    cross (projection t s r _ a).val.2.2 (splitChar c d) = splitChar c d := by
  obtain ⟨z,hz,he⟩ := has_rowSupport a
  rw [he,preservesSelected_iff hz.1,← selected_iff]
  change (∀ i, selected (weight t s r _ (rowSupport a) i).1 = selected i.1) ↔
    ∀ i, selected (weight t s r _ (rowSupport a)⁻¹ i).1 = selected i.1
  rw [map_inv]
  let p := weight t s r _ (rowSupport a)
  constructor
  · intro h i
    simpa [p] using (h (p.symm i)).symm
  · intro h i
    simpa [p] using (h (p i)).symm

theorem projected_stabilizer (a : matrixGroup t s r (Fin c ⊕ Fin d)) :
    PreservesSelected a.val.val ↔
      ∃! u : stabilizer t s r c d, merge t s r c d u.val = (projection t s r _ a).val := by
  rw [projected_character]
  have hp := (projection t s r _ a).prop
  have he := stabilizer_iff t s r c d (projection t s r _ a).val
  rw [and_iff_right hp] at he
  rw [← he]
  exact ⟨fun ⟨u,hu⟩ ↦ ⟨u,hu,fun v hv ↦ Subtype.ext
    (merge_injective t s r c d (hv.trans hu.symm))⟩,ExistsUnique.exists⟩

/-- The merged stabilizer inside the intersection with the even signed group. -/
def inclusion (t s r c d : ℕ) :
    stabilizer t s r c d →* realWeyl t s r (Fin c ⊕ Fin d) where
  toFun u := ⟨merge t s r c d u.val,
    ((stabilizer_iff t s r c d _).mp ⟨u,rfl⟩).1⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' u v := Subtype.ext (map_mul (merge t s r c d) u.val v.val)

theorem inclusion_injective : Function.Injective (inclusion t s r c d) :=
  fun _ _ h ↦ Subtype.ext (merge_injective t s r c d (congrArg Subtype.val h))

/-- The matrix subgroup preserving the marked split coordinates. -/
def colourGroup (t s r c d : ℕ) : Subgroup (matrixGroup t s r (Fin c ⊕ Fin d)) :=
  (inclusion t s r c d).range.comap (projection t s r _)

theorem mem_colourGroup (a : matrixGroup t s r (Fin c ⊕ Fin d)) :
    a ∈ colourGroup t s r c d ↔ PreservesSelected a.val.val := by
  rw [projected_stabilizer]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u,congrArg Subtype.val hu,fun v hv ↦ inclusion_injective
      ((show inclusion t s r c d v = projection t s r _ a from Subtype.ext hv).trans hu.symm)⟩
  · rintro ⟨u,hu,_⟩
    exact ⟨u,Subtype.ext hu⟩

def colourProjection (t s r c d : ℕ) :
    colourGroup t s r c d →* (inclusion t s r c d).range :=
  ((projection t s r _).comp (colourGroup t s r c d).subtype).codRestrict _
    (fun a ↦ a.prop)

theorem colour_surjective : Function.Surjective (colourProjection t s r c d) := by
  intro u
  have h : sectionMap t s r _ u.val ∈ colourGroup t s r c d := by
    change projection t s r _ (sectionMap t s r _ u.val) ∈ (inclusion t s r c d).range
    rw [projection_section]
    exact u.prop
  exact ⟨⟨_,h⟩,Subtype.ext (projection_section u.val)⟩

theorem colour_kernel (a : colourGroup t s r c d) :
    a ∈ (colourProjection t s r c d).ker ↔ Centralizes a.val.val.val := by
  rw [← projection_kernel]
  exact ⟨fun h ↦ congrArg Subtype.val (MonoidHom.mem_ker.mp h),
    fun h ↦ MonoidHom.mem_ker.mpr (Subtype.ext (MonoidHom.mem_ker.mp h))⟩

/-- The matrix character stabilizer modulo the same diagonal centralizer. -/
def colourQuotient (t s r c d : ℕ) :
    (colourGroup t s r c d ⧸ (colourProjection t s r c d).ker) ≃* stabilizer t s r c d :=
  (QuotientGroup.quotientKerEquivOfSurjective _ colour_surjective).trans
    (MonoidHom.ofInjective inclusion_injective).symm

end BMSZ.Counting.Wreath.TypeD.Lines
