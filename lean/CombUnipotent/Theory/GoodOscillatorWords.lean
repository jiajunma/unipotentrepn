import CombUnipotent.Theory.GoodOscillatorTangent

/-! # Uniqueness of triangular evaluations by commuting one Lie generator at a time -/

noncomputable section

namespace BMSZ.Theory.GoodOscillator
open Analysis Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open Filter Topology
open scoped Classical InnerProductSpace

open Analysis.SectionTen.InductionStep Analysis.RootDensity
variable {B : Type} [Ring B] [Algebra ℂ B] {g : Submodule ℂ B}

/-- Ordered multiplication in the enveloping algebra, with letters in the
complex span of its Lie generators. -/
def prod (xs : List g) : B := (xs.map Subtype.val).prod

theorem prod_nil : prod ([] : List g) = 1 := rfl

theorem prod_cons (x : g) (xs : List g) : prod (x :: xs) = x.val * prod xs := rfl

theorem prod_append (xs ys : List g) : prod (xs ++ ys) = prod xs * prod ys := by
  simp only [prod,List.map_append,List.prod_append]

theorem commute_through (h : ∀ x ∈ g, ∀ y ∈ g, x*y-y*x ∈ g)
    (F : Module.Dual ℂ B) (n : ℕ) (ih : ∀ xs : List g, xs.length ≤ n → F (prod xs) = 0)
    (m : g) (hm : ∀ y, F (y*m.val) = 0)
    (xs ys : List g) (hlen : xs.length + ys.length ≤ n) :
    F (prod xs * m.val * prod ys) = 0 := by
  induction ys generalizing xs with
  | nil => rw [prod_nil,mul_one,hm]
  | cons z zs hz =>
    let c : g := ⟨_,h _ m.prop _ z.prop⟩
    have hh := ih (xs ++ c :: zs) (by simpa using hlen)
    have ht := hz (xs ++ [z]) (by
      simp only [List.length_append,List.length_singleton]
      simp only [List.length_cons] at hlen
      omega)
    rw [prod_append,prod_cons] at hh
    rw [prod_append,prod_cons,prod_nil,mul_one] at ht
    have he : prod xs * m.val * prod (z :: zs) =
        prod xs * (c.val * prod zs) + prod xs * z.val * m.val * prod zs := by
      simp only [c,prod_cons,sub_mul,mul_sub,mul_assoc,sub_add_cancel]
    rw [he,map_add,hh,ht,zero_add]

theorem zero_of_words (h : Algebra.adjoin ℂ (g : Set B) = ⊤) (F : Module.Dual ℂ B)
    (hf : ∀ xs : List g, F (prod xs) = 0) (x : B) : F x = 0 := by
  let P (y : B) := ∀ xs : List g, F (prod xs * y) = 0
  have hx : x ∈ Algebra.adjoin ℂ (g : Set B) := by rw [h]; trivial
  have ht : ∀ y, P y → P (x*y) := by
    refine Algebra.adjoin_induction (motive := fun a _ ↦ ∀ y, P y → P (a*y)) ?_ ?_ ?_ ?_ hx
    · intro r hr y hy xs
      have he := hy (xs ++ [⟨r,hr⟩])
      rwa [prod_append,prod_cons,prod_nil,mul_one,mul_assoc] at he
    · intro c y hy xs
      rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,mul_smul_comm,map_smul,hy,
        smul_zero]
    · intro a b _ _ ha hb y hy xs
      rw [add_mul,mul_add,map_add,ha y hy xs,hb y hy xs,zero_add]
    intro a b _ _ ha hb y hy
    rw [mul_assoc]
    exact ha _ (hb _ hy)
  simpa only [prod_nil,mul_one,one_mul] using ht 1 (fun xs ↦ by rw [mul_one,hf]) []

end BMSZ.Theory.GoodOscillator
