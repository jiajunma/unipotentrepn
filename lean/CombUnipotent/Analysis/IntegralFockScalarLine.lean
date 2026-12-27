import CombUnipotent.Analysis.IntegralFockNativeMotion
import CombUnipotent.Analysis.CompactVacuumCharacter

/-! # Individual splittings with the two prescribed compact characters -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.DualMotion
open Heisenberg RootDensity Two

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {s a : Signature} {t : G → Coord s.rank} {r : H → Coord a.rank} {l : ℕ}
  {X : Defining s t} {Y : Defining a r} (D : DualMotion X Y l)
  [IsTopologicalGroup G] [LocallyCompactSpace G] [IsTopologicalGroup H] [LocallyCompactSpace H]
  (hs : Function.Surjective X.data.rep) (ht : Function.Surjective Y.data.rep)
  (A : CompactLine X) (B : CompactLine Y)

def ScalarData : Prop :=
  (∃ u : D.first.Split, ∀ g ∈ Kernel.compact X.data.rep,
    (u.z g : ℂ) = A.value g ^ (-exponent s.kind (imbalance a))) ∧
  (∃ v : D.last.Split, ∀ b ∈ Kernel.compact Y.data.rep,
    (v.z b : ℂ) = B.value b ^ exponent a.kind (imbalance s))

include hs in
theorem normalized_iff :
    (∃ P, Implements D.basis X.data.rep Y.data.rep P ∧ Normalized P A B) ↔
      D.ScalarData A B := by
  rw [ScalarData,← D.compact_iff hs (fun g ↦ A.value g ^ (-exponent s.kind (imbalance a)))
    (fun b ↦ B.value b ^ exponent a.kind (imbalance s))
    (by rw [A.one,one_zpow]) (by rw [B.one,one_zpow])]
  constructor
  · rintro ⟨P,hp,hp'⟩
    exact ⟨P,hp,fun _ hg _ hb ↦ hp'.value hg hb⟩
  rintro ⟨P,hp,hp'⟩
  let Q : DualPair X Y P := ⟨D.howe,D.basis,hp⟩
  refine ⟨P,hp,?_⟩
  intro g hg b hb
  rw [(Two.Fock.vacuum_line Q hg hb).1,hp' g hg b hb]
  rfl

include hs ht in
theorem unique (P Q : Oscillator (G × H) l)
    (hp : Implements D.basis X.data.rep Y.data.rep P)
    (hq : Implements D.basis X.data.rep Y.data.rep Q)
    (he : ∀ g ∈ Kernel.compact X.data.rep, ∀ b ∈ Kernel.compact Y.data.rep,
      P.vacuum (g,b) = Q.vacuum (g,b)) (p : G × H) (x : Model l) :
    (P.atPoint p).op x = (Q.atPoint p).op x := by
  obtain ⟨u,v,h⟩ := D.extract hs P hp
  obtain ⟨w,y,h'⟩ := D.extract hs Q hq
  have e (g) (hg : g ∈ Kernel.compact X.data.rep) (b) (hb : b ∈ Kernel.compact Y.data.rep) :
      (u.z g : ℂ) * (v.z b : ℂ) = (w.z g : ℂ) * (y.z b : ℂ) := by
    rw [← D.compact hs u v g b hg hb,← D.compact hs w y g b hg hb]
    have e' := he g hg b hb
    rw [Oscillator.vacuum_eq,Oscillator.vacuum_eq,h,h',← Oscillator.vacuum_eq,
      ← Oscillator.vacuum_eq] at e'
    exact e'
  have e₁ := u.ext_of_compact w _ (Kernel.determines_of_surjective _ hs) (by
    intro g hg
    apply Circle.ext
    simpa only [v.one,y.one,Circle.coe_one,mul_one] using e g hg 1 (Kernel.compact _).one_mem)
  have e₂ := v.ext_of_compact y _ (Kernel.determines_of_surjective _ ht) (by
    intro b hb
    apply Circle.ext
    simpa only [u.one,w.one,Circle.coe_one,one_mul] using e 1 (Kernel.compact _).one_mem b hb)
  rw [h,h']
  change (u.oscillator.atPoint p.1).op ((v.oscillator.atPoint p.2).op x) =
    (w.oscillator.atPoint p.1).op ((y.oscillator.atPoint p.2).op x)
  rw [u.op,v.op,w.op,y.op,e₁,e₂]

end BMSZ.Analysis.Symplectic.DualMotion
