import CombUnipotent.Analysis.IntegralFockMotion

/-! # Necessary and sufficient scalar conditions, including the compact normalization -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.DualMotion
open Heisenberg RootDensity

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {s a : Signature} {t : G → Coord s.rank} {r : H → Coord a.rank} {l : ℕ}
  {X : Defining s t} {Y : Defining a r} (D : DualMotion X Y l)
  [IsTopologicalGroup G] [LocallyCompactSpace G] [IsTopologicalGroup H] [LocallyCompactSpace H]
  (hs : Function.Surjective X.data.rep)

theorem extract (P : Oscillator (G × H) l) (hp : Implements D.basis X.data.rep Y.data.rep P) :
    ∃ (u : D.first.Split) (v : D.last.Split),
      ∀ a x, (P.atPoint a).op x = ((D.oscillator u v hs).atPoint a).op x := by
  let A := P.pull (MonoidHom.inl G H) (continuous_id.prodMk continuous_const)
  obtain ⟨u,hu⟩ := D.first.extract A (by
    intro g p
    obtain ⟨x,z,rfl⟩ := point_surj p
    change (P.atPoint (g,1)).sym _ = _
    rw [hp,D.src,map_one])
  obtain ⟨v,hv⟩ := D.last.extract P.second (by
    intro b p
    obtain ⟨x,z,rfl⟩ := point_surj p
    change (P.atPoint (1,b)).sym _ = _
    rw [hp,D.tgt,map_one])
  refine ⟨u,v,?_⟩
  rintro ⟨g,b⟩ x
  change (P.atPoint (g,b)).op x =
    (u.oscillator.atPoint g).op ((v.oscillator.atPoint b).op x)
  rw [v.op,← hv,u.op,← hu]
  change _ = (P.atPoint (g,1)).op ((P.atPoint (1,b)).op x)
  simpa using P.mul (g,1) (1,b) x

include hs in
theorem exists_iff :
    (∃ P, Implements D.basis X.data.rep Y.data.rep P) ↔
      Nonempty D.first.Split ∧ Nonempty D.last.Split := by
  constructor
  · rintro ⟨P,hp⟩
    obtain ⟨u,v,_⟩ := D.extract hs P hp
    exact ⟨⟨u⟩,⟨v⟩⟩
  · rintro ⟨⟨u⟩,⟨v⟩⟩
    exact ⟨D.oscillator u v hs,D.implements hs u v⟩

include hs in
theorem compact_iff (χ : G → ℂ) (ψ : H → ℂ) (hχ : χ 1 = 1) (hψ : ψ 1 = 1) :
    (∃ P, Implements D.basis X.data.rep Y.data.rep P ∧
      ∀ g ∈ Kernel.compact X.data.rep, ∀ b ∈ Kernel.compact Y.data.rep,
        P.vacuum (g,b) = χ g * ψ b) ↔
      (∃ u : D.first.Split, ∀ g ∈ Kernel.compact X.data.rep, (u.z g : ℂ) = χ g) ∧
      (∃ v : D.last.Split, ∀ b ∈ Kernel.compact Y.data.rep, (v.z b : ℂ) = ψ b) := by
  constructor
  · rintro ⟨P,hp,hk⟩
    obtain ⟨u,v,he⟩ := D.extract hs P hp
    have e (g) (hg : g ∈ Kernel.compact X.data.rep) (b) (hb : b ∈ Kernel.compact Y.data.rep) : (u.z g : ℂ) * (v.z b : ℂ) = χ g * ψ b := by
      rw [← D.compact hs u v g b hg hb,← hk g hg b hb,Oscillator.vacuum_eq,
        Oscillator.vacuum_eq,he]
    refine ⟨⟨u,?_⟩,⟨v,?_⟩⟩
    · intro g hg
      simpa only [v.one,Circle.coe_one,hψ,mul_one] using e g hg 1 (Kernel.compact _).one_mem
    intro b hb
    simpa only [u.one,Circle.coe_one,hχ,one_mul] using e 1 (Kernel.compact _).one_mem b hb
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    refine ⟨D.oscillator u v hs,D.implements hs u v,fun g hg b hb ↦ ?_⟩
    rw [D.compact hs u v g b hg hb,hu g hg,hv b hb]

end BMSZ.Analysis.Symplectic.DualMotion
