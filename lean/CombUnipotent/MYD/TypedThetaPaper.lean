import CombUnipotent.MYD.TypedTheta
import CombUnipotent.MYD.TypedAugment
import CombUnipotent.MYD.TruncationDescent

/-! # The ordinary lifts of (9.31) and (9.32) with an arbitrary defect

For B and D the defect is twice k. The augmentation parameter depends
on the original input row function. For C and M specify the diagonal
entry in doubled coordinates and the character exponent independently.
-/

noncomputable section
namespace BMSZ.Orbit.MYD.Theta
open _root_.ILS _root_.ACResult BMSZ.Analysis
variable {γ : RootType} {p q : ℤ} {E : ILS}

/-- Twice the two entries of the augmentation in (9.31). -/
def bdWeight (p q : ℤ) (k : ℕ) (E : ILS) : ℤ × ℤ :=
  (2*(p-E.sign.1-E.firstColSign.2+k),2*(q-E.sign.2-E.firstColSign.1+k))

def bdExponent (γ : RootType) (p q : ℤ) : ℤ :=
  if γ = .D then (p-q)/2 else (p-q+1)/2

/-- Term of (9.31) before extending linearly. -/
def bdTerm (γ : RootType) (p q : ℤ) (k : ℕ) (E : ILS) : MarkedCycle :=
  Augment.marked (ordinary γ) (bdWeight p q k E)
    (linearT (bdExponent γ p q) (linearTruncate (k,k) (generator E)))

theorem bdTerm_pad (γ : RootType) (p q : ℤ) (k : ℕ) (E : ILS) :
    bdTerm γ p q k E.pad = bdTerm γ p q k E := by
  simp only [bdTerm,bdWeight,sign_pad,firstColSign_pad,generator,pad_marked]

def bd (γ : RootType) (p q : ℤ) (k : ℕ) : MarkedCycle →ₗ[ℤ] MarkedCycle :=
  Finsupp.linearCombination ℤ fun x : MarkedPoint ↦ bdTerm γ p q k (Classical.choose x.property)

theorem bd_generator (γ : RootType) (p q : ℤ) (k : ℕ) (E : ILS) :
    bd γ p q k (generator E) = bdTerm γ p q k E := by
  rw [bd,generator,Finsupp.linearCombination_single,one_smul]
  exact ILS.of_pad (bdTerm_pad γ p q k) (Subtype.ext (Classical.choose_spec E.marked.property))

theorem bd_maps (ho : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D) (p q : ℤ) (k : ℕ) :
    (markedSpan (ordinary γ).dual).map (bd γ p q k) ≤ markedSpan (ordinary γ) := by
  have hm : (ordinary γ).dual = .C ∨ (ordinary γ).dual = .M := by
    rcases ho with rfl|rfl|rfl <;> decide
  have hz : Allowed (ordinary γ).dual ((k : ℤ),k) := by
    rcases hm with e|e <;> rw [e] <;>
      simp [Allowed,RowOK,oddFree,SYD.absPair]
  apply maps_span
  intro X hX
  rw [bd_generator,bdTerm]
  have h₁ := truncate_maps hz (Submodule.mem_map_of_mem (generator_mem hX))
  have h₂ := T_maps hm (bdExponent γ p q) (Submodule.mem_map_of_mem h₁)
  exact Augment.marked_span _ _ (Submodule.mem_map_of_mem h₂)

/-- The sum of the truncations in the first two lines of (9.32). -/
def split (δ : ℕ) : MarkedCycle →ₗ[ℤ] MarkedCycle :=
  ∑ i ∈ Finset.range (δ+1), linearTruncate (i, (δ : ℤ)-i)

/-- Formula (9.32), with d equal to twice the new row multiplicity.
The exponent is fixed from the source signature before any truncation. -/
def cm (γ : RootType) (j : ℤ) (δ : ℕ) (d : ℤ) : MarkedCycle →ₗ[ℤ] MarkedCycle :=
  (linearT j).comp ((Augment.marked (ordinary γ) (d,d)).comp (split δ))

theorem split_maps {s : Kind} (hs : s = .B ∨ s = .D) (δ : ℕ) :
    (markedSpan s).map (split δ) ≤ markedSpan s := by
  rintro _ ⟨u,hu,rfl⟩
  rw [split,LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro i _
  exact truncate_maps (allowed_free ((free_iff s).mpr hs) _) (Submodule.mem_map_of_mem hu)

theorem cm_maps (hm : γ = .C ∨ γ = .M) (j : ℤ) (δ : ℕ) (d : ℤ) :
    (markedSpan (ordinary γ).dual).map (cm γ j δ d) ≤ markedSpan (ordinary γ) := by
  have ho : (ordinary γ).dual = .B ∨ (ordinary γ).dual = .D := by
    rcases hm with rfl|rfl <;> decide
  have ht : ordinary γ = .C ∨ ordinary γ = .M := by
    rcases hm with rfl|rfl <;> decide
  rintro _ ⟨u,hu,rfl⟩
  have h₁ := split_maps ho δ (Submodule.mem_map_of_mem hu)
  have h₂ := Augment.marked_span (ordinary γ) (d,d) (Submodule.mem_map_of_mem h₁)
  exact T_maps ht j (Submodule.mem_map_of_mem h₂)

/-- The first two lines of (9.31) on the actual typed submodules. -/
def bdMap (ho : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D) (p q : ℤ) (k : ℕ) :
    markedSpan (ordinary γ).dual →ₗ[ℤ] markedSpan (ordinary γ) :=
  (bd γ p q k).restrict fun _ hv ↦ bd_maps ho p q k (Submodule.mem_map_of_mem hv)

/-- The first two lines of (9.32) on the actual typed submodules. -/
def cmMap (hm : γ = .C ∨ γ = .M) (j : ℤ) (δ : ℕ) (d : ℤ) :
    markedSpan (ordinary γ).dual →ₗ[ℤ] markedSpan (ordinary γ) :=
  (cm γ j δ d).restrict fun _ hv ↦ cm_maps hm j δ d (Submodule.mem_map_of_mem hv)

/-- The two metaplectic exponents differ by an additional T for every defect. -/
theorem corrected_M (u v : ℤ) (δ : ℕ) (d : ℤ) :
    cm .M ((u-v+1)/2) δ d = (linearT 1).comp (cm .M ((u-v-1)/2) δ d) := by
  rw [show (u-v+1)/2 = (u-v-1)/2+1 by omega,cm,cm,linearT_add]
  rfl

end BMSZ.Orbit.MYD.Theta
