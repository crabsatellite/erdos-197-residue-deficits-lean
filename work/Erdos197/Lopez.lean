import Erdos197.Interval
import Erdos197Tower.Witness

/-!
# The cited affine-window route (short note, §6.2, TeX 361–370)

The finite obstruction is the pinned Lopez Lemma W*, not a consequence of the
main residue-deficit theorem. Pull back the position ranking on the manuscript's
integer set along the affine ray; its anchors become the indices 0 and 1.
-/

namespace ResidueDeficits

/-- For the set's actual position map, some one of the first four points of the
full affine block comes before at least one of its two fixed anchors. -/
theorem lopez_affine_window_witness {S : Set ℤ} {p : ℤ → ℕ}
    (hinj : Set.InjOn p S) (hfree : APFree S p) {w δ M : ℤ}
    (hδ : 1 ≤ δ) (hM : 8 ≤ M) (hw : w ∈ S) (hwδ : w + δ ∈ S)
    (hX : ∀ k ∈ Set.Icc M (2*M+6), w + δ*k ∈ S) :
    ∃ k ∈ Set.Icc M (M+3), p (w+δ*k) < p w ∨ p (w+δ*k) < p (w+δ) := by
  let f (k : ℕ) : ℤ := w + δ*(k : ℤ)
  let S' : Set ℕ := f ⁻¹' S
  let p' (k : ℕ) : ℕ := p (f k)
  have hmono : StrictMono f := by
    intro i j hij
    have hc : (i : ℤ) < (j : ℤ) := by exact_mod_cast hij
    exact add_lt_add_right (mul_lt_mul_of_pos_left hc (by omega : 0 < δ)) w
  have adm : Erdos197Tower.Adm S' p' := by
    refine ⟨?_, ?_⟩
    · intro x y hx hy he
      exact hmono.injective (hinj hx hy he)
    · intro x y z hx hy hz hxy he
      have he' : (x : ℤ) + (z : ℤ) = 2*(y : ℤ) := by exact_mod_cast he
      have hfx : f x + f z = 2*f y := by
        dsimp [f]
        nlinarith only [congrArg (δ * ·) he']
      have hyz : y < z := by omega
      exact hfree.midpoint_before_iff hx hy hz (hmono hxy) (hmono hyz) hfx
  have hMN : 8 ≤ M.toNat := by omega
  have hi (k : ℕ) (hL : M.toNat ≤ k) (hR : k ≤ 2*M.toNat+6) : k ∈ S' := by
    change f k ∈ S
    exact hX _ ⟨by omega, by omega⟩
  have hw' : 0 ∈ S' := by
    change w + δ*((0 : ℕ) : ℤ) ∈ S
    simpa using hw
  have hwδ' : 0 + 1 ∈ S' := by
    change w + δ*((1 : ℕ) : ℤ) ∈ S
    simpa using hwδ
  obtain ⟨j, a, hj, ha, hlt⟩ :=
    Erdos197Tower.witness (w := 0) (δ := 1) adm (by omega) hMN hw' hwδ'
      (by simpa only [one_mul, zero_add] using hi)
  simp only [one_mul, zero_add, p', f] at hlt
  refine ⟨(M.toNat + j : ℕ), ⟨by omega, by omega⟩, ?_⟩
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
  · exact Or.inl (by simpa using hlt)
  · exact Or.inr (by simpa using hlt)

/-- Corollary I*: with fixed anchors a full [M,2M+6] affine window can occur
for only finitely many M≥8. The finite position cap is the larger anchor rank. -/
theorem lopez_fixed_anchor_windows_finite {S : Set ℤ} {p : ℤ → ℕ}
    (hinj : Set.InjOn p S) (hfree : APFree S p) {w δ : ℤ}
    (hδ : 1 ≤ δ) (hw : w ∈ S) (hwδ : w + δ ∈ S) :
    ({M : ℤ | 8 ≤ M ∧ ∀ k ∈ Set.Icc M (2*M+6), w+δ*k ∈ S}).Finite := by
  obtain ⟨B, hB⟩ := positions_bounded p hinj (max (p w) (p (w+δ)))
  refine (Set.finite_Icc 8 (B-w)).subset ?_
  intro M hM
  obtain ⟨hMin, hX⟩ := hM
  obtain ⟨k, hk, hlt⟩ := lopez_affine_window_witness hinj hfree hδ hMin hw hwδ hX
  have hmem := hX k ⟨hk.1, by have := hk.2; omega⟩
  have hkδ : k ≤ δ*k := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hδ (show 0 ≤ k from le_trans (by omega) hk.1)
  refine ⟨hMin, ?_⟩
  by_contra! hlarge
  have he : B < w+δ*k := by have := hk.1; omega
  have hlate := hB _ hmem he
  rcases hlt with hlt | hlt
  · exact (not_lt_of_ge ((le_max_left (p w) (p (w+δ))).trans hlate.le)) hlt
  · exact (not_lt_of_ge ((le_max_right (p w) (p (w+δ))).trans hlate.le)) hlt

end ResidueDeficits
