import CombUnipotent.Specht.PairingExpansion
import CombUnipotent.CountingProof.WeylReciprocity

/-! # Frobenius reciprocity at a pairing stabilizer -/

noncomputable section

namespace BMSZ.Counting.Matching
open Pieri
open OAI.Saxl Finset
open scoped Classical
variable {P Q R S : YoungDiagram} {a b n : ℕ}

open Equiv Representation
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (m : Pairing n) (ρ : Representation ℂ (Perm (Fin n)) V)

/-- The hyperoctahedral subgroup in Proposition 7.1, in any pairing of the letters. -/
def wreath : Subgroup (Perm (Fin n)) where
  carrier := {g | move m g = m}
  one_mem' := move_one m
  mul_mem' {g h} hg hh := by
    change move m _ = _
    rw [move_mul,show move m g = m from hg]
    exact hh
  inv_mem' {g} hg := by
    have := move_mul m g g⁻¹
    rwa [mul_inv_cancel,move_one,show move m g = m from hg,eq_comm] at this

theorem mem_wreath (g : Perm (Fin n)) :
    g ∈ wreath m ↔ m.val * g = g * m.val := by
  change move m g = m ↔ _
  rw [Subtype.ext_iff]
  change g⁻¹ * m.val * g = _ ↔ _
  rw [mul_assoc,inv_mul_eq_iff_eq_mul]

def permutePairs (g : Perm (Fin n)) : Perm (Pairing n) where
  toFun a := move a g
  invFun a := move a g⁻¹
  left_inv a := by simp [← move_mul]
  right_inv a := by simp [← move_mul]

abbrev basis (n : ℕ) := Pi.basisFun ℂ (Pairing n)

theorem basis_move {a b : Pairing n} {g : Perm (Fin n)} (h : move a g = b) :
    action n g (basis n b) = basis n a := by
  subst b
  funext x
  change basis n _ (move x g) = _
  have he : move x g = move a g ↔ x = a := (permutePairs g).injective.eq_iff
  simp [basis,Pi.single_apply,he]

abbrev fixed := characterSpace 1 (ρ.comp (wreath m).subtype)

def eval : (action n).IntertwiningMap ρ →ₗ[ℂ] fixed m ρ where
  toFun F := ⟨F (basis n m),by
    intro g
    change ρ g.val (F _) = (1:ℂ) • _
    rw [← IntertwiningMap.isIntertwining _ _ F,basis_move (show move m g.val = m from g.prop),
      one_smul]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem eval_injective : Function.Injective (eval m ρ) := by
  intro F H e
  have he : F (basis n m) = H (basis n m) := congrArg Subtype.val e
  apply IntertwiningMap.ext
  apply (basis n).ext
  intro a
  obtain ⟨g,hg⟩ := move_transitive a m
  change F _ = H _
  rw [← basis_move hg,IntertwiningMap.isIntertwining _ _ F,
    IntertwiningMap.isIntertwining _ _ H,he]

def orbit (v : fixed m ρ) (a : Pairing n) := ρ (move_transitive a m).choose v.val

theorem orbit_value (v : fixed m ρ) {a : Pairing n} {g : Perm (Fin n)}
    (h : move a g = m) : orbit m ρ v a = ρ g v.val := by
  let r := (move_transitive a m).choose
  have hr : move a r = m := (move_transitive a m).choose_spec
  have hm : g⁻¹ * r ∈ wreath m := by
    change move m _ = m
    rw [← h,← move_mul,mul_inv_cancel_left,hr,h]
  have hv : ρ (g⁻¹ * r) v.val = (1:ℂ) • v.val := v.prop ⟨_,hm⟩
  rw [one_smul] at hv
  have hh := congrArg (ρ g) hv
  rwa [← mul_apply_eq_comp,← map_mul,mul_inv_cancel_left] at hh

def fromFixed (v : fixed m ρ) : (action n).IntertwiningMap ρ where
  toLinearMap := (basis n).constr ℂ (orbit m ρ v)
  isIntertwining' g := by
    apply (basis n).ext
    intro b
    let a := move b g⁻¹
    have h : move a g = b := by simp [a,← move_mul]
    obtain ⟨r,hr⟩ := move_transitive b m
    have ha : move a (g*r) = m := by rw [move_mul,h,hr]
    rw [LinearMap.comp_apply,LinearMap.comp_apply,basis_move h,
      Module.Basis.constr_basis,Module.Basis.constr_basis,
      orbit_value m ρ v ha,orbit_value m ρ v hr,map_mul,mul_apply_eq_comp]

def fixedEquiv : (action n).IntertwiningMap ρ ≃ₗ[ℂ] fixed m ρ :=
  LinearEquiv.ofBijective (eval m ρ) ⟨eval_injective m ρ,fun v ↦ ⟨fromFixed m ρ v,by
    apply Subtype.ext
    change (basis n).constr ℂ (orbit m ρ v) (basis n m) = _
    rw [Module.Basis.constr_basis,orbit_value m ρ v (move_one m),map_one,one_apply_eq_self]⟩⟩

end BMSZ.Counting.Matching
