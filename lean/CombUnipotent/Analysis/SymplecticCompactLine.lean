import CombUnipotent.Analysis.SymplecticSumCompact
import CombUnipotent.Analysis.SymplecticTensor

/-! # The determinant and genuine square root on the compact subgroup -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg RootDensity QuotientDual Topology

namespace Two
open Heisenberg.TensorIdentification OrthogonalSum

variable {G H L Y : Type*} [Group G] [Group H] [Group L] [Group Y]
  {S T U R : Signature} {t : H → Coord S.rank} {r : G → Coord T.rank}
  {u : Y → Coord U.rank} {s : L → Coord R.rank}
  {A : Defining S t} {X : Defining T r} {D : Defining R s} {Z : Defining U u}
  {j : G →* L} {ι : Y →* L}

/-- The types using a determinant on the positive grade. -/
def unitaryGrade (k : Kind) := k = .C ∨ k = .M ∨ k = .Dstar

def imbalance (S : Signature) : ℤ := (S.p : ℤ) - S.q

/-- The integer power of the compact determinant line in Section 4.3.
For the metaplectic group the line itself is the genuine square root. -/
def exponent (k : Kind) (v : ℤ) : ℤ :=
  match k with
  | .M => v
  | .C | .Dstar => v / 2
  | _ => 0

def gradeDet (A : Defining S t) (h : H) :=
  LinearMap.det (positive A.space (A.data.rep h))

/-- Values are used only on the inverse image of the maximal compact.
Genuineness distinguishes the two lifts, even over a zero dimensional group. -/
structure CompactLine (A : Defining S t) where
  value : H → ℂ
  one : value 1 = 1
  mul : ∀ h ∈ Kernel.compact A.data.rep, ∀ k ∈ Kernel.compact A.data.rep,
    value (h * k) = value h * value k
  phase : unitaryGrade S.kind → A.space.d = -1
  det : S.kind = .C ∨ S.kind = .Dstar →
    ∀ h ∈ Kernel.compact A.data.rep, value h = gradeDet A h
  square : S.kind = .M → ∀ h ∈ Kernel.compact A.data.rep, value h ^ 2 = gradeDet A h
  genuine : S.kind = .M → ∀ h, A.data.rep h = 1 → value h = 1 → h = 1

theorem gradeDet_kernel {h : H} (e : A.data.rep h = 1) : gradeDet A h = 1 := by
  unfold gradeDet
  have he : positive A.space 1 = LinearMap.id := by
    apply LinearMap.ext
    exact plus_add_minus A.space
  rw [e,he,LinearMap.det_id]

theorem ker_compact {h : H} (e : A.data.rep h = 1) : h ∈ Kernel.compact A.data.rep := by
  change (A.data.rep h).val ∈ A.space.compactGroup
  rw [e]
  exact A.space.compactGroup.one_mem

namespace CompactLine
variable (a : CompactLine A)

theorem ne {h : H} (hh : h ∈ Kernel.compact A.data.rep) : a.value h ≠ 0 := by
  intro hz
  have he := a.mul h hh _ ((Kernel.compact _).inv_mem hh)
  rw [mul_inv_cancel,a.one,hz,zero_mul] at he
  exact one_ne_zero he

theorem deck {h : H} (hm : S.kind = .M) (e : A.data.rep h = 1) (hn : h ≠ 1) :
    a.value h = -1 := by
  have he := a.square hm _ (ker_compact e)
  rw [gradeDet_kernel e,pow_two] at he
  exact (mul_self_eq_one_iff.mp he).resolve_left (fun h' ↦ hn (a.genuine hm h e h'))

theorem square_deck (a : CompactLine A) (hu : unitaryGrade S.kind)
    (hs : Function.Surjective A.data.rep) {h : H} (hh : h ∈ Kernel.compact A.data.rep) :
    ∃ z u : H, A.data.rep z = 1 ∧ u ∈ Kernel.compact A.data.rep ∧ h = z * (u * u) := by
  obtain ⟨w,hw,hw'⟩ := compact_square A.space (a.phase hu) (A.data.rep h) hh
  obtain ⟨u,rfl⟩ := hs w
  exact ⟨h * (u * u)⁻¹,u,by rw [map_mul,map_inv,map_mul,hw',mul_inv_cancel],hw,
    (inv_mul_cancel_right h (u * u)).symm⟩

theorem lift (b : CompactLine X) (c : CompactLine D)
    (hm : T.kind = .M) (hm' : R.kind = .M) (hs : Function.Surjective X.data.rep)
    (hj : Function.Injective j)
    (hker : ∀ g, X.data.rep g = 1 → D.data.rep (j g) = 1)
    (hk : ∀ g ∈ Kernel.compact X.data.rep, j g ∈ Kernel.compact D.data.rep)
    (δ : ℤ)
    (hdet : ∀ g ∈ Kernel.compact X.data.rep, gradeDet D (j g) = gradeDet X g ^ δ)
    (hd : δ = 1 ∨ δ = -1)
    {g : G} (hg : g ∈ Kernel.compact X.data.rep) :
    c.value (j g) = b.value g ^ δ := by
  obtain ⟨z,w,hz,hw,rfl⟩ := b.square_deck (Or.inr (Or.inl hm)) hs hg
  have ht : c.value (j z) = b.value z ^ δ := by
    by_cases he : z = 1
    · rw [he,map_one,c.one,b.one,one_zpow]
    · rw [b.deck hm hz he,c.deck hm' (hker z hz) (fun e ↦ he (hj (e.trans (map_one j).symm)))]
      rcases hd with rfl|rfl <;> simp
  have hsq : c.value (j w) ^ 2 = (b.value w ^ 2) ^ δ := by
    rw [c.square hm' _ (hk _ hw),b.square hm _ hw,hdet _ hw]
  have hz' := ker_compact hz
  have hw' := (Kernel.compact X.data.rep).mul_mem hw hw
  rw [map_mul,c.mul _ (hk _ hz') _ (hk _ hw'),b.mul _ hz' _ hw',ht,
    map_mul,c.mul _ (hk _ hw) _ (hk _ hw),b.mul _ hw _ hw,← sq,← sq,hsq,mul_zpow]

end CompactLine


end Two
end BMSZ.Analysis.Symplectic
