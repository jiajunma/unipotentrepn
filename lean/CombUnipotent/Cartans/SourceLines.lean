import CombUnipotent.Cartans.Monomial
import CombUnipotent.Cartans.SourceLayout

/-! # Products and induction in stages at the level of Cartan lines -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

variable {G H A B : Type} [Group G] [Group H] [Group A] [Group B]

theorem prod_inj {f : G →* A} {g : H →* B}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (f.prodMap g) :=
  fun _ _ he ↦ Prod.ext (hf (congrArg Prod.fst he)) (hg (congrArg Prod.snd he))

namespace Line

def prod (L : Line A) (M : Line B) : Line (A × B) where
  K := L.K × M.K
  incl := L.incl.prodMap M.incl
  inj := prod_inj L.inj M.inj
  sign := pairChar L.sign M.sign

def along (L : Line A) (f : A →* B) (hf : Function.Injective f) : Line B where
  K := L.K
  incl := f.comp L.incl
  inj := hf.comp L.inj
  sign := L.sign

variable [Finite A] [Finite B]

theorem prod_char (L : Line A) (M : Line B) :
    (L.prod M).induced.character = (outer L.induced M.induced).character := by
  refine Eq.trans ?_ (CrossAction.outer_ind L.incl M.incl
    (characterLine L.sign) (characterLine M.sign))
  apply CrossAction.transport _ _ _ _ (Equiv.refl (L.K × M.K)) 1
  · exact fun _ ↦ (mul_one _).trans (one_mul _).symm
  · rintro ⟨k,j⟩
    change (outer (characterLine L.sign) (characterLine M.sign)).character (k,j) =
      (characterLine (pairChar L.sign M.sign)).character (k,j)
    rw [char_outer,line_char,line_char,line_char]
    rfl

theorem along_char (L : Line A) (f : A →* B) (hf : Function.Injective f) :
    (L.along f hf).induced.character = (ind f L.induced).character :=
  (CrossAction.trans f L.incl (characterLine L.sign)).symm

theorem through_product {W : Type} [Group W] [Finite W] (L : Line A) (M : Line B)
    (f : A × B →* W) (hf : Function.Injective f) :
    ((L.prod M).along f hf).induced.character =
      (ind f (outer L.induced M.induced)).character := by
  rw [along_char]
  exact CrossAction.transport _ _ _ _ (Equiv.refl _) 1
    (fun _ ↦ (mul_one _).trans (one_mul _).symm)
    (fun g ↦ congrFun (L.prod_char M).symm g)

end Line

/-- The inducing subgroup, its sign, and the map restricting from the
ambient cross-action group to integral coordinates. -/
structure Row (G : Type) [Group G] where
  W : Type
  [group : Group W]
  [finite : Finite W]
  incl : G →* W
  line : Line W

attribute [instance] Row.group Row.finite

namespace Row

def trace (R : Row G) (g : G) := R.line.induced.character (R.incl g)

def prod (R : Row G) (S : Row H) : Row (G × H) where
  W := R.W × S.W
  incl := R.incl.prodMap S.incl
  line := R.line.prod S.line

theorem trace_prod (R : Row G) (S : Row H) :
    (R.prod S).trace = external R.trace S.trace := by
  funext ⟨x,y⟩
  exact (congrFun (R.line.prod_char S.line) (R.incl x,S.incl y)).trans
    (char_outer _ _ _ _)

def pull (R : Row H) (f : G →* H) : Row G where
  W := R.W
  incl := R.incl.comp f
  line := R.line

end Row

end BMSZ.Counting.Cartans
