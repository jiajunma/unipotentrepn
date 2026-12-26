import CombUnipotent.JInduction.Springer
import CombUnipotent.Specht.CartanCount

/-! # Reindexing all six Cartan sums by the actual Lusztig support -/

noncomputable section

namespace BMSZ.Counting.CellSum
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols
variable {xs ys : DualPart} {s : Kind} {i : Branch} {z : Signs}

/-- The metaplectic index forgets the order of a pair. The other five
indices retain their primitive selection. -/
def Key (ys : DualPart) : Kind → Type
  | .M => Classes ys
  | t => Selected ys (root t)

def keyOf (ys : DualPart) (s : Kind) : Selected ys (root s) → Key ys s :=
  match s with
  | .M => fun u ↦ ⟨imageM ys u, u,rfl⟩
  | .B | .C | .D | .Cstar | .Dstar => id

def choice (ys : DualPart) (s : Kind) : Key ys s → Selected ys (root s) :=
  match s with
  | .M => fun k ↦ k.prop.choose
  | .B | .C | .D | .Cstar | .Dstar => id

@[simp] theorem key_choice (ys : DualPart) (s : Kind) (k : Key ys s) :
    keyOf ys s (choice ys s k) = k := by
  cases s with
  | M => exact Subtype.ext (Set.mem_range.mp k.prop).choose_spec
  | _ => rfl

instance finite_key : Finite (Key ys s) :=
  Finite.of_injective _ (Function.LeftInverse.injective (key_choice ys s))

theorem key_eq (h : OrbitInput ys (root s)) (u v : Selected ys (root s)) :
    keyOf ys s u = keyOf ys s v ↔ Related u v := by
  cases s with
  | M =>
    have he := unordered_M (xs := ys) h.parity u.prop v.prop
    refine ⟨fun h₀ ↦ ?_, fun h₀ ↦ ?_⟩
    · rcases he.mp (congrArg (fun k : Classes ys ↦ k.val) h₀) with h|h
      · exact Or.inl h
      · exact Or.inr ⟨rfl,h⟩
    · exact Subtype.ext (he.mpr (h₀.imp_right And.right))
  | _ => simp [keyOf, Related, root, id]; rfl

def selectedPair (ys : DualPart) (s : Kind) (k : Key ys s) :=
  shapes ys (root s) (choice ys s k).val

def cellLabel (h : DualOrbit xs (root s)) (i : Branch) (k : Key (good xs s) s) :
    DirectSupport h i := ⟨parameter h i (choice _ _ k),
      (direct_parameter h i _).mpr ⟨_,rfl⟩⟩

theorem cell_bijective (h : DualOrbit xs (root s)) (i : Branch) :
    Function.Bijective (cellLabel h i) := by
  constructor
  · intro k l he
    have hk := (parameter_iff h i _ _).mp (congrArg Subtype.val he)
    simpa only [key_choice] using (key_eq (ys := good xs s) h.good _ _).mpr hk
  · rintro ⟨v,hv⟩
    obtain ⟨w,rfl⟩ := (direct_parameter h i _).mp hv
    exact ⟨keyOf _ _ w, Subtype.ext ((parameter_iff h i _ _).mpr
      ((key_eq h.good _ _).mp (key_choice _ _ _)))⟩

def cell (h : DualOrbit xs (root s)) (i : Branch) :
    Key (good xs s) s ≃ DirectSupport h i := Equiv.ofBijective _ (cell_bijective h i)

theorem cell_label (h : DualOrbit xs (root s)) (i : Branch) (k : Key (good xs s) s) :
    (cell h i k).val =
      encode xs s i (Bad.shapes (badDiagram h), selectedPair (good xs s) s k) := rfl

theorem cell_selected (h : DualOrbit xs (root s)) (i : Branch)
    (w : Selected (good xs s) (root s)) :
    cell h i (keyOf _ _ w) = directCell h i (Quotient.mk _ w) := by
  refine Subtype.ext ?_
  rw [directCell_apply]
  exact (parameter_iff h i _ _).mpr ((key_eq h.good _ _).mp (key_choice _ _ _))

end BMSZ.Counting.CellSum
