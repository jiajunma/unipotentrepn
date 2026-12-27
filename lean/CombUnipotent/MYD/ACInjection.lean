import CombUnipotent.MYD.ACInjectionLabels

/-! # Taking the associated cycle on the union of ordinary real forms -/

namespace BMSZ.Construction
open Analysis (Kind)
open DualPart Orbit Counting
variable {xs : DualPart} {s : Kind} {z z' : Signs}

/-- A nonzero marked cycle fixes its real form when all its terms have
the prescribed BV width and signature. No row gap is required. -/
theorem SimpleSupport.signature {γ : RootType} {L : ILS.MarkedCycle}
    (h : SimpleSupport xs γ z L) (h' : SimpleSupport xs γ z' L) : z = z' := by
  obtain ⟨x,hx⟩ := Finsupp.support_nonempty_iff.mpr h.1
  obtain ⟨E,hE,hs,he⟩ := (h.2.2 x hx).2
  obtain ⟨F,hF,hs',he'⟩ := (h'.2.2 x hx).2
  have heq : E = F := by
    rw [← ILS.readRows_marked hE.width,← ILS.readRows_marked hF.width,he,he']
  rw [heq] at hs
  simpa [SYD.intPair,Prod.ext_iff] using hs.symm.trans hs'

/-- Take the marked cycle on the disjoint union over all signatures. -/
noncomputable def allOrdinaryCycles (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (a : Σ z, Labels xs s z) : ILS.MarkedCycle := ordinaryCycle h hr a.1 a.2

theorem allOrdinaryCycles_injective (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (hg : ACGap xs (root s)) : Function.Injective (allOrdinaryCycles h hr) := by
  rintro ⟨z,t⟩ ⟨z',u⟩ he
  change ordinaryCycle h hr z t = ordinaryCycle h hr z' u at he
  have ht := simple h hr t
  rw [he] at ht
  obtain rfl := ht.signature (simple h hr u)
  exact congrArg (Sigma.mk z) (ordinaryCycle_injective h hr hg z he)

theorem allOrdinaryCycles_injective_of_noFour (h : OrbitInput xs (root s))
    (hr : quaternionic s = false) (hn : NoFour xs) :
    Function.Injective (allOrdinaryCycles h hr) :=
  allOrdinaryCycles_injective h hr (hn.acGap h)

/-- Transfer from the checked label map to the abstract packet under
the same external input as the exhaustion theorem. -/
theorem Howe.ac_injective_of_gap {U : Type*} [Finite U] {A : Type} (m : Howe A)
    (h : OrbitInput xs (root s)) (hr : quaternionic s = false) (hg : ACGap xs (root s))
    (hi : UpperInput U xs s z) (f : Labels xs s z → U) (incl : U → A)
    (hm : ∀ t, incl (f t) = m.ordinaryMap h hr z t) :
    Function.Injective (m.ac xs s z ∘ incl) := by
  have hb := thm_5_2 h hi (f := f) (Or.inl ⟨hr,A,m,incl,hm⟩)
  intro a b he
  obtain ⟨t,rfl⟩ := hb.2 a
  obtain ⟨u,rfl⟩ := hb.2 b
  apply congrArg f
  apply ordinaryCycle_injective h hr hg z
  simpa only [Function.comp_apply,hm,m.ac_eq h hr] using he

end BMSZ.Construction
