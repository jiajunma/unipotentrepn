import CombUnipotent.Cartans.SpCounts

/-! # All cross orbits of the symplectic and metaplectic Cartans -/

noncomputable section

namespace BMSZ.Counting.CartanSp
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB
open scoped Classical

variable {T A B G : Type} {k n b g : ℕ} {m : Bool}

/-- The real Cartan index. -/
@[ext] structure Shape (n : ℕ) where
  pairs : ℕ
  split : ℕ
  planes : ℕ
  size : 2*pairs + split + planes = n

abbrev Shape.coords (x : Shape n) := Space (Fin x.pairs) (Fin x.split) x.planes

/-- Integral pairs, half-integral pairs, the two integral split colours,
half-integral split slots and compact planes. -/
@[ext] structure Label (m : Bool) (b g : ℕ) where
  t : ℕ
  u : ℕ
  c : ℕ
  d : ℕ
  l : ℕ
  k : ℕ
  bad : badSize m (2*t+c+d) (2*u+l) = b
  good : goodSize m (2*t+c+d) (2*u+l) k = g

def Label.shape (z : Label m b g) : Shape (b+g) := by
  have hb := z.bad
  have hg := z.good
  refine ⟨z.t+z.u,z.c+z.d+z.l,z.k,?_⟩
  cases m <;> simp only [badSize,goodSize,Bool.false_eq_true,↓reduceIte] at hb hg <;> omega

variable [Fintype B] [Fintype G]

abbrev Forms (B G : Type) [Fintype B] [Fintype G] :=
  Shape (Fintype.card B + Fintype.card G)

def order (B G : Type) [Fintype B] [Fintype G] (x : Forms B G) : B ⊕ G ≃ x.coords :=
  Fintype.equivOfCardEq (by
    have := x.size
    simp only [Fintype.card_sum,Shape.coords,Space,Axes,Doubled,Fintype.card_prod,
      Fintype.card_bool,Fintype.card_fin]
    omega)

abbrev Entry (m : Bool) (B G : Type) [Fintype B] [Fintype G] :=
  Label m (Fintype.card B) (Fintype.card G)

namespace ParameterFrame

variable {e : B ⊕ G ≃ Space T A k} [Fintype T] [Fintype A]

def entry (v : ParameterFrame m e) : Entry m B G :=
  ⟨v.data.t₁,v.data.t₂,v.data.c,v.data.d,v.data.a',k,v.sizes.1,v.sizes.2⟩

theorem same_entry (v z : ParameterFrame m e) :
    v.entry = z.entry ↔ ∃ u : Cross B G, u • v.point = z.point := by
  rw [same,data_orbit,Assignment.orbit_iff]
  constructor
  · intro h
    have ht : v.data.t₁ = z.data.t₁ := congrArg Label.t h
    have hu : v.data.t₂ = z.data.t₂ := congrArg Label.u h
    have hc : v.data.c = z.data.c := congrArg Label.c h
    have hd : v.data.d = z.data.d := congrArg Label.d h
    have hl : v.data.a' = z.data.a' := congrArg Label.l h
    constructor
    · funext i
      cases i
      · exact ht
      · exact hu
    · funext i
      rcases i with _|(_|_)
      · exact hl
      · exact hc
      · exact hd
  · rintro ⟨h,h'⟩
    exact Label.ext (congrFun h false) (congrFun h true) (congrFun h' (some false))
      (congrFun h' (some true)) (congrFun h' none) rfl

def pointEntry : Point m e → Entry m B G :=
  Quotient.lift entry fun v z h ↦ (same_entry v z).mpr
    ⟨1,(one_smul _ _).trans (Quotient.sound h)⟩

theorem pointEntry_iff (v z : Point m e) :
    pointEntry v = pointEntry z ↔ ∃ u : Cross B G, u • z = v := by
  rcases v with ⟨v⟩
  rcases z with ⟨z⟩
  exact eq_comm.trans (same_entry z v)

def orbitEntry : MulAction.orbitRel.Quotient (Cross B G) (Point m e) → Entry m B G :=
  Quotient.lift pointEntry fun v z ↦ (pointEntry_iff v z).mpr

theorem orbitEntry_injective :
    Function.Injective (orbitEntry (m := m) (e := e)) := by
  rintro ⟨v⟩ ⟨z⟩ h
  exact Quotient.sound ((pointEntry_iff v z).mp h)

end ParameterFrame

abbrev All (m : Bool) (e : ∀ x : Forms B G, B ⊕ G ≃ x.coords) :=
  Σ x, MulAction.orbitRel.Quotient (Cross B G) (Point m (e x))

variable {e : ∀ x : Forms B G, B ⊕ G ≃ x.coords}

def read (z : All m e) : Entry m B G := ParameterFrame.orbitEntry z.2

theorem read_shape (z : All m e) : (read z).shape = z.1 := by
  rcases z with ⟨x,⟨⟨v⟩⟩⟩
  have hp := v.data.complex_count
  have ha := v.data.split_count
  rw [Fintype.card_fin] at hp ha
  exact Shape.ext hp ha rfl

theorem read_injective : Function.Injective (read (m := m) (e := e)) := by
  rintro ⟨x,v⟩ ⟨y,z⟩ h
  have he : x = y := (read_shape ⟨x,v⟩).symm.trans
    ((congrArg Label.shape h).trans (read_shape ⟨y,z⟩))
  subst y
  exact congrArg (Sigma.mk x) (ParameterFrame.orbitEntry_injective h)

theorem read_surjective : Function.Surjective (read (m := m) (e := e)) := by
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
  obtain ⟨v,hv⟩ := realized m (e z.shape) x (by rw [hi,hh]; exact z.bad)
    (by rw [hi,hh]; exact z.good)
  refine ⟨⟨z.shape,Quotient.mk _ v.point⟩,?_⟩
  change v.entry = z
  unfold ParameterFrame.entry
  exact Label.ext ((congrArg Assignment.t₁ hv).trans h₁) ((congrArg Assignment.t₂ hv).trans h₄)
    ((congrArg Assignment.c hv).trans h₂) ((congrArg Assignment.d hv).trans h₃)
    ((congrArg Assignment.a' hv).trans h₅) rfl

def crossOrbits (m : Bool) (e : ∀ x : Forms B G, B ⊕ G ≃ x.coords) :
    All m e ≃ Entry m B G :=
  Equiv.ofBijective read ⟨read_injective,read_surjective⟩

end BMSZ.Counting.CartanSp
