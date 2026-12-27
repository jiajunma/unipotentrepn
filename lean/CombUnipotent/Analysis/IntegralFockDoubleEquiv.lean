import CombUnipotent.Analysis.IntegralFockDoubleTransport

/-! # Uniqueness of a standard realization over an isometry of defining spaces -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.MatrixChange
open Heisenberg RootDensity Symplectic Symplectic.Two Positive.ClassicalRoots OrthogonalSum

variable {A U : ClassicalGroup} (D : MatrixChange A U) (a : A.CoverData) (u : U.CoverData)

theorem back {g : A.G} {v : U.G} (h : U.native.cover.proj v = D.project g) :
    D.symm.project v = A.native.cover.proj g := by
  apply A.matrix.rep.injective
  rw [D.symm.project_eq]
  change D.symm.conjugate (U.matrix.rep (U.native.cover.proj v)) = _
  rw [h,D.project_eq]
  exact D.conjugate_back _

include a in
theorem determine {F T : A.G → A.G} (hF : Continuous F) (hT : Continuous T)
    (he : ∀ x, A.native.cover.proj (F x) = A.native.cover.proj (T x))
    (hk : ∀ k : A.native.K, T k ∈ A.native.K)
    (hv : ∀ k : A.native.K, a.standard.line.value (F k) = a.standard.line.value (T k)) :
    ∀ g, F g = T g := by
  refine a.agree a hF hT he ?_
  intro k
  by_cases h : A.sig.kind = .M
  · have hk' : F k ∈ A.native.K := by
      change A.native.cover.proj _ ∈ A.matrix.compact
      rw [he]
      exact hk k
    exact congrArg Subtype.val (NativeMiddle.compactPair_injective a h
      (show NativeMiddle.compactPair a ⟨_,hk'⟩ = NativeMiddle.compactPair a ⟨_,hk k⟩ from
        Prod.ext (he _) (hv k)))
  exact a.linear h (he _)

include a u in
theorem inverse (m : A.G →* U.G) (n : U.G →* A.G) (hc : Continuous m) (hd : Continuous n)
    (hm : ∀ g, U.native.cover.proj (m g) = D.project g)
    (hn : ∀ v, A.native.cover.proj (n v) = D.symm.project v)
    (hp : ∀ k : A.native.K, u.standard.line.value (m k) = a.standard.line.value k)
    (hq : ∀ k : U.native.K, a.standard.line.value (n k) = u.standard.line.value k) :
    Function.LeftInverse n m := by
  refine determine a (hd.comp hc) continuous_id
    (fun g ↦ (hn _).trans (D.back (hm g))) (fun k ↦ k.property) ?_
  intro k
  exact (hq ⟨_,D.lifts_compact hm k⟩).trans (hp k)

include a u in
theorem equivalence :
    ∃! m : A.G ≃ₜ* U.G, (∀ g, U.native.cover.proj (m g) = D.project g) ∧
      ∀ k : A.native.K, u.standard.line.value (m k) = a.standard.line.value k := by
  obtain ⟨m,hc,hm,hp⟩ := D.lift a u
  obtain ⟨n,hd,hn,hq⟩ := D.symm.lift u a
  have hl := D.inverse a u m n hc hd hm hn hp hq
  have hr := D.symm.inverse u a n m hd hc hn hm hq hp
  let e : A.G ≃ₜ* U.G := ⟨⟨⟨m,n,hl,hr⟩,map_mul m⟩,hc,hd⟩
  refine ⟨e,⟨hm,hp⟩,?_⟩
  rintro b ⟨hb,hb'⟩
  have h : ∀ x : U.G, b (n x) = x := determine u (b.continuous.comp hd) continuous_id
    (fun g ↦ (hb _).trans (D.symm.back (hn g))) (fun k ↦ k.property)
    (fun k ↦ (hb' ⟨_,D.symm.lifts_compact hn k⟩).trans (hq k))
  ext x
  exact (congrArg b (hl x).symm).trans (h (m x))

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.MatrixChange
