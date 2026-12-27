import CombUnipotent.Cartans.EvenLabels

/-! # Unoriented cross orbits across all orthogonal Cartans -/

noncomputable section

namespace BMSZ.Counting.CartanD
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp
open scoped Classical

variable {B G : Type} {p q : ℕ} [Fintype B] [Fintype G]

abbrev Orders (B G : Type) (p q : ℕ) := ∀ x : Shape p q, B ⊕ G ≃ x.axes

def order (h : p+q = 2*(Fintype.card B + Fintype.card G)) : Orders B G p q :=
  fun x ↦ Fintype.equivOfCardEq (by
    have := x.pos
    have := x.neg
    simp only [Fintype.card_sum,Shape.axes,Space,Axes,Doubled,Fintype.card_prod,
      Fintype.card_bool,Fintype.card_fin]
    omega)

/-- Orbits of the enlarged signed action, before the simultaneous parity cut. -/
abbrev All (e : Orders B G p q) :=
  Σ x : Shape p q, MulAction.orbitRel.Quotient (Cross B G) (Point x.s x.r (e x))

variable {e : Orders B G p q}

def read (z : All e) : Entry B G p q := Packet.orbitEntry z.1 z.2

theorem read_shape (z : All e) : (read z).shape = z.1 := by
  rcases z with ⟨x,⟨⟨v⟩⟩⟩
  exact v.shape_entry

theorem read_injective : Function.Injective (read (e := e)) := by
  rintro ⟨x,v⟩ ⟨y,z⟩ h
  have he : x = y := (read_shape ⟨x,v⟩).symm.trans
    ((congrArg Label.shape h).trans (read_shape ⟨y,z⟩))
  subst y
  exact congrArg (Sigma.mk x) (Packet.orbitEntry_injective h)

theorem read_surjective : Function.Surjective (read (e := e)) := by
  intro z
  let p : Fin z.shape.pairs ≃ Fin z.t ⊕ Fin z.u := finSumFinEquiv.symm
  let q : Fin z.shape.split ≃ (Fin z.c ⊕ Fin z.d) ⊕ Fin z.l :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))
  let y := base (Fin z.t) (Fin z.u) (Fin z.c) (Fin z.d) (Fin z.l)
  let x := y.reindex p q
  have hp := x.complex_count
  have ha := x.split_count
  change x.t₁ + x.t₂ = Fintype.card (Fin (z.t+z.u)) at hp
  change x.c + x.d + x.a' = Fintype.card (Fin (z.c+z.d+z.l)) at ha
  rw [Fintype.card_fin] at hp ha
  obtain ⟨ht,hc,hd⟩ := y.reindex_counts p q
  obtain ⟨ht',hc',hd'⟩ := Assignment.base_counts (Fin z.t) (Fin z.u) (Fin z.c) (Fin z.d) (Fin z.l)
  simp only [Fintype.card_fin] at ht' hc' hd'
  have h₁ : x.t₁ = z.t := ht.trans ht'
  have h₂ : x.c = z.c := hc.trans hc'
  have h₃ : x.d = z.d := hd.trans hd'
  have h₄ : x.t₂ = z.u := by omega
  have h₅ : x.a' = z.l := by omega
  have hi : x.badCount = 2*z.t + z.c + z.d := by rw [Assignment.badCount,h₁,h₂,h₃]
  have hh : halfCount x = 2*z.u + z.l := by rw [halfCount,h₄,h₅]
  obtain ⟨v,hv⟩ := realized false (e z.shape) x (by rw [hi,hh]; exact z.bad)
    (by rw [hi,hh]; exact z.good)
  refine ⟨⟨z.shape,Quotient.mk _ (Packet.mk v).point⟩,?_⟩
  change (Packet.mk v).entry z.shape = z
  unfold Packet.entry
  exact Label.ext ((congrArg Assignment.t₁ hv).trans h₁) ((congrArg Assignment.t₂ hv).trans h₄)
    ((congrArg Assignment.c hv).trans h₂) ((congrArg Assignment.d hv).trans h₃)
    ((congrArg Assignment.a' hv).trans h₅) rfl rfl

def allOrbits (e : Orders B G p q) : All e ≃ Entry B G p q :=
  Equiv.ofBijective read ⟨read_injective,read_surjective⟩

instance : Finite (All e) := Finite.of_injective read read_injective

def rep (z : All e) : Packet z.1.s z.1.r (e z.1) := z.2.out.out

theorem rep_entry (z : All e) : (rep z).entry z.1 = read z := by
  change Packet.pointEntry z.1 (Quotient.mk _ z.2.out.out) = Packet.orbitEntry z.1 z.2
  rw [Quotient.out_eq]
  exact congrArg (Packet.orbitEntry z.1) (Quotient.out_eq z.2)

end BMSZ.Counting.CartanD
