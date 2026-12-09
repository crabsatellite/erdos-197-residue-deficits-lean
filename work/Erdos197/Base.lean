import Mathlib.Data.Int.Interval
import Mathlib.Order.OrderIsoNat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace ResidueDeficits

/-- The position of the numerical midpoint is outside the two endpoint positions. -/
def APFree {α : Type*} [LT α] (S : Set ℤ) (p : ℤ → α) : Prop :=
  ∀ ⦃a b c : ℤ⦄, a ∈ S → b ∈ S → c ∈ S → a < b → b < c → a + c = 2 * b →
    (p b < p a ∧ p b < p c) ∨ (p a < p b ∧ p c < p b)

theorem APFree.endpoints_before_iff {α : Type*} [Preorder α] {S : Set ℤ} {p : ℤ → α} (hp : APFree S p)
    {a b c : ℤ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (h₁ : a < b) (h₂ : b < c) (hap : a + c = 2 * b) :
    p a < p b ↔ p c < p b := by
  rcases hp ha hb hc h₁ h₂ hap with h | h
  · exact iff_of_false (lt_asymm h.1) (lt_asymm h.2)
  · exact iff_of_true h.1 h.2

theorem APFree.midpoint_before_iff {α : Type*} [Preorder α] {S : Set ℤ} {p : ℤ → α} (hp : APFree S p)
    {a b c : ℤ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (h₁ : a < b) (h₂ : b < c) (hap : a + c = 2 * b) :
    p b < p a ↔ p b < p c := by
  rcases hp ha hb hc h₁ h₂ hap with h | h
  · exact iff_of_true h.1 h.2
  · exact iff_of_false (lt_asymm h.1) (lt_asymm h.2)

theorem APFree.mono {S T : Set ℤ} {p : ℤ → ℕ} (hp : APFree S p) (h : T ⊆ S) :
    APFree T p := by
  intro a b c ha hb hc
  exact hp (h ha) (h hb) (h hc)

/-- An enumeration gives an injective natural-valued position map. Conversely, an
infinite image in the naturals reindexes in increasing order to a genuine enumeration. -/
def ThreePermutable (S : Set ℤ) : Prop :=
  S.Infinite ∧ (∀ x ∈ S, 0 < x) ∧ ∃ p : ℤ → ℕ, Set.InjOn p S ∧ APFree S p

theorem threePermutable_restrict {S T : Set ℤ} (hS : ThreePermutable S)
    (hTS : T ⊆ S) (hT : T.Infinite) : ThreePermutable T := by
  obtain ⟨_, hpos, p, hinj, hfree⟩ := hS
  exact ⟨hT, fun x hx => hpos x (hTS hx), p, hinj.mono hTS, hfree.mono hTS⟩

/-- The exact affine pull-back on any infinite positive-integer subset (TeX lem:pullback). -/
theorem affine_pullback {S T : Set ℤ} (hS : ThreePermutable S) {Q a : ℤ}
    (hQ : 1 ≤ Q) (_ha : 0 ≤ a) (hT : T.Infinite) (hpos : ∀ x ∈ T, 0 < x)
    (hmap : ∀ x ∈ T, Q * x + a ∈ S) : ThreePermutable T := by
  obtain ⟨_, _, p, hinj, hfree⟩ := hS
  have hqp : 0 < Q := by omega
  refine ⟨hT, hpos, fun x => p (Q * x + a), ?_, ?_⟩
  · intro x hx y hy hxy
    have he := hinj (hmap x hx) (hmap y hy) hxy
    have hmul : Q * x = Q * y := by omega
    exact mul_left_cancel₀ hqp.ne' hmul
  · intro x y z hx hy hz hxy hyz hAP
    have hxy' : Q * x + a < Q * y + a := by
      exact add_lt_add_left (mul_lt_mul_of_pos_left hxy hqp) a
    have hyz' : Q * y + a < Q * z + a := by
      exact add_lt_add_left (mul_lt_mul_of_pos_left hyz hqp) a
    have he : (Q * x + a) + (Q * z + a) = 2 * (Q * y + a) := by nlinarith only [congrArg (Q * ·) hAP]
    exact hfree (hmap x hx) (hmap y hy) (hmap z hz) hxy' hyz' he

/-- Exact order of a manuscript enumeration, encoded using zero-based indices. -/
def APFreeEnumeration (S : Set ℤ) (e : ℕ ≃ S) : Prop :=
  ∀ ⦃a b c : S⦄, a.val < b.val → b.val < c.val → a.val + c.val = 2 * b.val →
    (e.symm b < e.symm a ∧ e.symm b < e.symm c) ∨
    (e.symm a < e.symm b ∧ e.symm c < e.symm b)

theorem threePermutable_iff_enumeration {S : Set ℤ} :
    ThreePermutable S ↔ (∀ x ∈ S, 0 < x) ∧ ∃ e : ℕ ≃ S, APFreeEnumeration S e := by
  classical
  constructor
  · rintro ⟨hSin, hSpos, p, hinj, hfree⟩
    letI : Infinite (p '' S : Set ℕ) := (hSin.image hinj).to_subtype
    have hB : Function.Bijective (fun x : S => (⟨p x.val, ⟨x.val, x.property, rfl⟩⟩ :
        (p '' S : Set ℕ))) := by
      constructor
      · intro x y h
        exact Subtype.ext (hinj x.property y.property (congrArg Subtype.val h))
      · rintro ⟨n, x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
    let f := Equiv.ofBijective _ hB
    let g := Nat.Subtype.orderIsoOfNat (p '' S)
    let e := g.toEquiv.trans f.symm
    have he (x y : S) : e.symm x < e.symm y ↔ p x.val < p y.val := by
      change g.symm (f x) < g.symm (f y) ↔ (f x).val < (f y).val
      exact g.symm.lt_iff_lt
    refine ⟨hSpos, e, ?_⟩
    intro a b c hab hbc hap
    simpa only [he] using hfree a.property b.property c.property hab hbc hap
  · rintro ⟨hSpos, e, hfree⟩
    letI : Infinite S := Infinite.of_injective e e.injective
    let p (x : ℤ) : ℕ := if hx : x ∈ S then e.symm ⟨x,hx⟩ else 0
    have hp {x : ℤ} (hx : x ∈ S) : p x = e.symm ⟨x,hx⟩ := dif_pos hx
    refine ⟨Set.infinite_coe_iff.mp inferInstance, hSpos, p, ?_, ?_⟩
    · intro a ha b hb hab
      rw [hp ha, hp hb] at hab
      exact congrArg Subtype.val (e.symm.injective hab)
    · intro a b c ha hb hc hab hbc hap
      rw [hp ha, hp hb, hp hc]
      exact hfree hab hbc hap

#print axioms affine_pullback
#print axioms threePermutable_iff_enumeration
end ResidueDeficits
