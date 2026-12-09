module

public import Erdos197Interval.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

/-!
# Lopez's Lemma W*
Extracted from Alex Lopez's erdos-197-tower-obstruction at
02aa8492070f7c17471e5d9cd834623eaa53d6f5. The two declarations below
are the W* dependency slice: the original `Adm` and `witness`.
Apache-2.0; see third-party/lopez/ for provenance and license.
-/


namespace Erdos197Tower

open Erdos197Interval

/-- `ρ` ranks the elements of `S` injectively, and the middle term `y` of every 3-term AP
`x < y < z` of `S` comes before both ends or after both (the *midpoint rule*). -/
structure Adm (S : Set ℕ) (ρ : ℕ → ℕ) : Prop where
  inj : ∀ x y, x ∈ S → y ∈ S → ρ x = ρ y → x = y
  mid : ∀ x y z, x ∈ S → y ∈ S → z ∈ S → x < y → x + z = 2 * y → (ρ y < ρ x ↔ ρ y < ρ z)


variable {S : Set ℕ} {ρ : ℕ → ℕ}

/-- **Lemma W\*.** Theorem I pulled back along `k ↦ w + δ k`: if `w, w + δ ∈ S` and
`w + δ k ∈ S` for `M ≤ k ≤ 2M + 6` (`M ≥ 8`), then some `w + δ (M + j)` with `j ≤ 3` comes
before `w + δ a` for some `a ≤ 1`. -/
theorem witness (hρ : Adm S ρ) {w δ M : ℕ} (hδ : 1 ≤ δ) (hM : 8 ≤ M) (hw : w ∈ S)
    (hwδ : w + δ ∈ S) (hX : ∀ k, M ≤ k → k ≤ 2 * M + 6 → w + δ * k ∈ S) :
    ∃ j a, j ≤ 3 ∧ a ≤ 1 ∧ ρ (w + δ * (M + j)) < ρ (w + δ * a) := by
  -- (W7) the affine map sends 3-term APs to 3-term APs; (W8) it is strictly increasing
  have key : ∀ x y z, x + z = 2 * y → (w + δ * x) + (w + δ * z) = 2 * (w + δ * y) := by
    intro x y z h
    have : δ * x + δ * z = 2 * (δ * y) := by rw [← mul_add, h]; ring
    omega
  have mono : ∀ x y, x < y → w + δ * x < w + δ * y := fun x y h => by
    have := Nat.mul_lt_mul_of_pos_left h (by omega : δ > 0)
    omega
  have hinj : Set.InjOn (fun k => ρ (w + δ * k)) (Set.Icc M (2 * M + 6)) := by
    intro x hx y hy h
    rw [Set.mem_Icc] at hx hy
    have := hρ.inj _ _ (hX x hx.1 hx.2) (hX y hy.1 hy.2) h
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · have := mono x y hxy; omega
    · rfl
    · have := mono y x hxy; omega
  have hAP : ∀ x y z : ℕ, x ∈ Set.Icc M (2 * M + 6) → z ∈ Set.Icc M (2 * M + 6) →
      x < y → y < z → y - x = z - y →
        ¬ (ρ (w + δ * x) < ρ (w + δ * y) ∧ ρ (w + δ * y) < ρ (w + δ * z)) ∧
          ¬ (ρ (w + δ * z) < ρ (w + δ * y) ∧ ρ (w + δ * y) < ρ (w + δ * x)) := by
    intro x y z hx hz hxy hyz hd
    rw [Set.mem_Icc] at hx hz
    have hxS := hX x hx.1 hx.2
    have hyS := hX y (by omega) (by omega)
    have hzS := hX z hz.1 hz.2
    have hm := hρ.mid _ _ _ hxS hyS hzS (mono x y hxy) (key x y z (by omega))
    have n₁ : ρ (w + δ * y) ≠ ρ (w + δ * x) := fun e => by
      have := hρ.inj _ _ hyS hxS e
      have := mono x y hxy
      omega
    have n₂ : ρ (w + δ * y) ≠ ρ (w + δ * z) := fun e => by
      have := hρ.inj _ _ hyS hzS e
      have := mono y z hyz
      omega
    omega
  -- Theorem I: some anchor constraint fails
  have hg := gadget_thm M hM (fun k => ρ (w + δ * k)) hinj hAP
  push Not at hg
  obtain ⟨j, a, hj, ha, hle⟩ := hg
  refine ⟨j, a, hj, ha, ?_⟩
  have hyS := hX (M + j) (by omega) (by omega)
  have hzS := hX (2 * (M + j) - a) (by omega) (by omega)
  have hxS : w + δ * a ∈ S := by
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
    · simpa using hw
    · simpa using hwδ
  -- `y = w + δ (M + j)` comes before `z = w + δ (2 (M + j) - a)`; the midpoint rule at
  -- `x = w + δ a < y < z` puts `y` before `x`
  have hne : ρ (w + δ * (M + j)) ≠ ρ (w + δ * (2 * (M + j) - a)) := fun e => by
    have := hρ.inj _ _ hyS hzS e
    have := mono (M + j) (2 * (M + j) - a) (by omega)
    omega
  have hlt : ρ (w + δ * (M + j)) < ρ (w + δ * (2 * (M + j) - a)) := by
    have hle' : ρ (w + δ * (M + j)) ≤ ρ (w + δ * (2 * (M + j) - a)) := hle
    omega
  exact (hρ.mid _ _ _ hxS hyS hzS (mono a (M + j) (by omega))
    (key a (M + j) (2 * (M + j) - a) (by omega))).2 hlt

end Erdos197Tower
