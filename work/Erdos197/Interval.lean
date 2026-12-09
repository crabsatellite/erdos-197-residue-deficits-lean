import Erdos197.Kasel

namespace ResidueDeficits

/-- Finite list positions precede only finitely many elements of a positive set. -/
theorem positions_bounded {S : Set ℤ} (p : ℤ → ℕ) (hp : Set.InjOn p S) (N : ℕ) :
    ∃ X : ℤ, ∀ x ∈ S, X < x → N < p x := by
  let A := {x : ℤ | x ∈ S ∧ p x ≤ N}
  have hfin : A.Finite :=
    (((Set.finite_Iic N).subset (show p '' A ⊆ Set.Iic N from by
      rintro _ ⟨x, hx, rfl⟩
      exact hx.2))).of_finite_image (hp.mono fun _ hx => hx.1)
  obtain ⟨X,hX⟩ := hfin.bddAbove
  exact ⟨X, fun x hx hlt => lt_of_not_ge fun hn => (not_le_of_gt hlt) (hX ⟨hx,hn⟩)⟩

theorem unbounded_of_positive_infinite {S : Set ℤ} (h : S.Infinite)
    (h₀ : ∀ x ∈ S, 0 < x) (X : ℤ) : ∃ x ∈ S, X < x := by
  by_contra! hn
  exact h ((Set.finite_Icc 1 X).subset fun x hx => ⟨by have := h₀ x hx; omega, hn x hx⟩)

/-- Manuscript rounding: set U=T-ceil((K+h)/2) and M=8 floor(U/8). -/
def roundedBlock (K h T : ℤ) : ℤ := 8 * ((T-(K+h+1)/2)/8)

theorem rounded_block_bounds (K h T : ℤ) (hh : K+16 ≤ h) :
    let M := roundedBlock K h T
    M % 8 = 0 ∧ T ≤ M+1+h ∧ 2*M+h ≤ 2*T-K ∧
      T-(K+h+1)/2-7 ≤ M := by
  dsimp [roundedBlock]
  omega

/-- The v1 interval obstruction via the exact two translated anchors and Kasel's C3. -/
theorem interval_obstruction {S : Set ℤ} (hS : ThreePermutable S) {K : ℤ} (hK : 0 ≤ K) :
    {T : ℤ | 0 < T ∧ Set.Icc T (2*T-K) ⊆ S}.Finite := by
  by_contra hinfty
  let A := {T : ℤ | 0 < T ∧ Set.Icc T (2*T-K) ⊆ S}
  have hA : A.Infinite := hinfty
  have unb := unbounded_of_positive_infinite hA (fun _ ht => ht.1)
  obtain ⟨T₀, hT₀, h₀⟩ := unb (K+30)
  let h := T₀-15
  have hh : K+16 ≤ h := by dsimp [h]; omega
  let S' := {m : ℤ | 0 < m ∧ m+h ∈ S}
  have hS' : S'.Infinite := by
    have hf : (S \ Set.Icc 1 h).Infinite := hS.1.diff (Set.finite_Icc 1 h)
    apply (Set.Infinite.image (f := fun x : ℤ => x-h) ?_ hf).mono
    · rintro _ ⟨x, hx, rfl⟩
      have hxpos := hS.2.1 x hx.1
      refine ⟨?_, ?_⟩
      · change 0 < x-h
        have hxnot := hx.2
        change ¬(1 ≤ x ∧ x ≤ h) at hxnot
        omega
      · have he : x-h+h = x := by omega
        change x-h+h ∈ S
        simpa only [he] using hx.1
    · intro x _ y _ e
      change x-h = y-h at e
      omega
  have hSP : ThreePermutable S' :=
    affine_pullback hS (Q:=1) (a:=h) (by omega) (by omega) hS'
      (fun _ hm => hm.1) (by intro m hm; simpa only [one_mul] using hm.2)
  have h15 : 15 ∈ S' := by
    have hmem : T₀ ∈ S := hT₀.2 ⟨le_rfl, by omega⟩
    have he : 15+h = T₀ := by dsimp [h]; omega
    exact ⟨by omega, he.symm ▸ hmem⟩
  have h16 : 16 ∈ S' := by
    have hmem : T₀+1 ∈ S := hT₀.2 ⟨by omega, by omega⟩
    have he : 16+h = T₀+1 := by dsimp [h]; omega
    exact ⟨by omega, he.symm ▸ hmem⟩
  obtain ⟨_, _, p, hpinj, hfree⟩ := hSP
  obtain ⟨X, hX⟩ := positions_bounded p hpinj (max (p 15) (p 16))
  obtain ⟨T,hT,hbig⟩ := unb (max 16 X+(K+h+1)/2+7)
  let M := roundedBlock K h T
  obtain ⟨hmod, hl, hr, hMlow⟩ := rounded_block_bounds K h T hh
  change M % 8 = 0 at hmod
  change T ≤ M+1+h at hl
  change 2*M+h ≤ 2*T-K at hr
  change T-(K+h+1)/2-7 ≤ M at hMlow
  have hM : 16 ≤ M := by omega
  have hMX : X ≤ M := by omega
  have hs : kaselBlock M ⊆ S' := by
    intro m hm
    have hml : M+1 ≤ m := hm.1
    have hmr : m ≤ 2*M := hm.2
    exact ⟨by omega, hT.2 ⟨by omega, by omega⟩⟩
  have hb {x : ℤ} (hlo : M+1 ≤ x) (hhi : x ≤ 2*M) : x ∈ kaselBlock M := ⟨hlo, hhi⟩
  have hafter {x : ℤ} (hx : x ∈ kaselBlock M) : max (p 15) (p 16) < p x :=
    hX x (hs hx) (by have := hx.1; change M+1 ≤ x at this; omega)
  have hb5 : M+5 ∈ kaselBlock M := hb (by omega) (by omega)
  have hb6 : M+6 ∈ kaselBlock M := hb (by omega) (by omega)
  have hb3 : M+3 ∈ kaselBlock M := hb (by omega) (by omega)
  have hA₁ : p (2*M-5) < p (M+5) :=
    (hfree.endpoints_before_iff h15 (hs hb5) (hs (hb (by omega) (by omega)))
      (by omega) (by omega) (by omega)).mp ((le_max_left _ _).trans_lt (hafter hb5))
  have hA₂ : p (2*M-3) < p (M+6) :=
    (hfree.endpoints_before_iff h15 (hs hb6) (hs (hb (by omega) (by omega)))
      (by omega) (by omega) (by omega)).mp ((le_max_left _ _).trans_lt (hafter hb6))
  have hA₃ : p (2*M-10) < p (M+3) :=
    (hfree.endpoints_before_iff h16 (hs hb3) (hs (hb (by omega) (by omega)))
      (by omega) (by omega) (by omega)).mp ((le_max_right _ _).trans_lt (hafter hb3))
  exact kasel_three_guard_core M hM hmod (hfree.mono hs) (hpinj.mono hs) hA₁ hA₂ hA₃

end ResidueDeficits

#print axioms ResidueDeficits.interval_obstruction
