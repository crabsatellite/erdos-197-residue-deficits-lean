import Erdos197.Base

namespace ResidueDeficits

section Zigzag

variable {α : Type*} [LinearOrder α] {S : Set ℤ} {p : ℤ → α}

/-- Two consecutive edges on an AP ladder necessarily have opposite signs. -/
theorem ladder_next_iff (hp : APFree S p) (base d : ℤ) (hd : 0 < d)
    (i : ℕ) (hi : base + d * (i : ℤ) ∈ S)
    (hj : base + d * ((i + 1 : ℕ) : ℤ) ∈ S)
    (hk : base + d * ((i + 2 : ℕ) : ℤ) ∈ S) :
    (p (base + d * (i : ℤ)) < p (base + d * ((i + 1 : ℕ) : ℤ))) ↔
      ¬(p (base + d * ((i + 1 : ℕ) : ℤ)) < p (base + d * ((i + 2 : ℕ) : ℤ))) := by
  have hcast1 : ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := by omega
  have hcast2 : ((i + 2 : ℕ) : ℤ) = (i : ℤ) + 2 := by omega
  have hxy : base + d * (i : ℤ) < base + d * ((i + 1 : ℕ) : ℤ) := by
    rw [hcast1, mul_add, mul_one]
    omega
  have hyz : base + d * ((i + 1 : ℕ) : ℤ) < base + d * ((i + 2 : ℕ) : ℤ) := by
    rw [hcast1, hcast2, mul_add, mul_add, mul_one, mul_two]
    omega
  have hap : (base + d * (i : ℤ)) + (base + d * ((i + 2 : ℕ) : ℤ)) =
      2 * (base + d * ((i + 1 : ℕ) : ℤ)) := by rw [hcast1, hcast2]; ring
  rcases hp hi hj hk hxy hyz hap with hh | hh
  · exact iff_of_false (lt_asymm hh.1) (not_not_intro hh.2)
  · exact iff_of_true hh.1 (lt_asymm hh.2)

/-- Kasel Lemmas 23/24: the comparison at the first edge determines every edge. -/
theorem ladder_phase (hp : APFree S p) (base d : ℤ) (hd : 0 < d)
    (N : ℕ) (hmem : ∀ i : ℕ, i ≤ N → base + d * (i : ℤ) ∈ S)
    (i : ℕ) (hi : i < N) :
    (p (base + d * (i : ℤ)) < p (base + d * ((i + 1 : ℕ) : ℤ))) ↔
      ((i % 2 = 0) ↔ p base < p (base + d)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hprev := ih (by omega)
    have hflip := ladder_next_iff hp base d hd i (hmem i (by omega))
      (hmem (i+1) (by omega)) (hmem (i+2) (by omega))
    have hpar : (i+1)%2 = 0 ↔ ¬ i%2 = 0 := by omega
    rw [hpar]
    by_cases hzero : i % 2 = 0 <;> by_cases hb : p base < p (base + d) <;> tauto

end Zigzag

section Flood

variable {α : Type*} [LinearOrder α] {lo hi : ℤ} {p : ℤ → α}

/-- The radius on the ladder of step twice the offset. -/
def mirrorRadius (d : ℤ) (i : ℕ) : ℤ := d + 2 * d * (i : ℤ)

theorem mirrorRadius_pos {d : ℤ} (hd : 0 < d) (i : ℕ) :
    0 < mirrorRadius d i := by
  unfold mirrorRadius
  have hi : (0 : ℤ) ≤ i := by omega
  nlinarith only [hd, mul_nonneg (show 0 ≤ 2*d by omega) hi]

theorem mirrorRadius_mono {d : ℤ} (hd : 0 < d) : Monotone (mirrorRadius d) := by
  intro i j hij
  unfold mirrorRadius
  have hcast : (i : ℤ) ≤ (j : ℤ) := by exact_mod_cast hij
  exact add_le_add_right (mul_le_mul_of_nonneg_left hcast (show 0 ≤ 2*d by omega)) d

theorem mirror_pair_outward (hp : APFree (Set.Icc lo hi) p) {c d : ℤ} (hd : 0 < d)
    {i : ℕ} (hl : lo ≤ c - mirrorRadius d i) (hh : c + mirrorRadius d i ≤ hi) :
    p c < p (c - mirrorRadius d i) ↔ p c < p (c + mirrorRadius d i) := by
  have hr := mirrorRadius_pos hd i
  exact hp.midpoint_before_iff ⟨hl, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, hh⟩
    (by omega) (by omega) (by omega)

theorem mirror_pair_inward (hp : APFree (Set.Icc lo hi) p) {c d : ℤ} (hd : 0 < d)
    {i : ℕ} (hl : lo ≤ c - mirrorRadius d i) (hh : c + mirrorRadius d i ≤ hi) :
    p (c - mirrorRadius d i) < p c ↔ p (c + mirrorRadius d i) < p c := by
  have hr := mirrorRadius_pos hd i
  exact hp.endpoints_before_iff ⟨hl, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, hh⟩
    (by omega) (by omega) (by omega)

/-- At adjacent radii, the two same-side edges have the same ascending-index sign.
Their indices in one ladder are 0 and 2i+2, both even. -/
theorem mirror_neighbor_sign (hp : APFree (Set.Icc lo hi) p) {c d : ℤ} (hd : 0 < d)
    (i : ℕ) (hl : lo ≤ c - mirrorRadius d (i+1)) (hh : c + mirrorRadius d (i+1) ≤ hi) :
    p (c - mirrorRadius d (i+1)) < p (c - mirrorRadius d i) ↔
      p (c + mirrorRadius d i) < p (c + mirrorRadius d (i+1)) := by
  let base := c - mirrorRadius d (i+1)
  let N := 2*i+3
  have hEnd : base + (2*d) * (N : ℤ) = c + mirrorRadius d (i+1) := by
    dsimp [base, N, mirrorRadius]
    ring
  have hL : base + 2*d = c - mirrorRadius d i := by
    dsimp [base, mirrorRadius]
    ring
  have hR : base + (2*d) * ((2*i+2 : ℕ) : ℤ) = c + mirrorRadius d i := by
    dsimp [base, mirrorRadius]
    ring
  have hmem (j : ℕ) (hj : j ≤ N) : base + (2*d) * (j : ℤ) ∈ Set.Icc lo hi := by
    have h₀ : (0 : ℤ) ≤ j := by omega
    have h₁ : (j : ℤ) ≤ N := by exact_mod_cast hj
    have h₂ := mul_nonneg (show 0 ≤ 2*d by omega) h₀
    have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*d by omega)
    exact ⟨by dsimp [base] at *; omega, by rw [← hEnd] at hh; omega⟩
  have hs := ladder_phase hp base (2*d) (by omega) N hmem (2*i+2) (by omega)
  have hN : (2*i+2+1 : ℕ) = N := by omega
  have hpar : (2*i+2)%2 = 0 := by omega
  rw [hN, hR, hEnd, hpar, hL] at hs
  simpa only [true_iff, eq_self] using hs.symm

/-- Kasel Lemma 26, outward one-step, in both directions and without choosing a phase. -/
theorem mirror_outward_step (hp : APFree (Set.Icc lo hi) p)
    (hinj : Set.InjOn p (Set.Icc lo hi)) {c d : ℤ} (hd : 0 < d)
    (i : ℕ) (hl : lo ≤ c - mirrorRadius d (i+1)) (hh : c + mirrorRadius d (i+1) ≤ hi) :
    p c < p (c + mirrorRadius d i) ↔ p c < p (c + mirrorRadius d (i+1)) := by
  have hr := mirrorRadius_pos hd (i+1)
  have hri := mirrorRadius_pos hd i
  have hstrict : mirrorRadius d i < mirrorRadius d (i+1) := by
    unfold mirrorRadius
    have hc : ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := by omega
    rw [hc]
    nlinarith only [hd]
  have hleft₀ : c - mirrorRadius d i ∈ Set.Icc lo hi := ⟨by omega, by omega⟩
  have hleft₁ : c - mirrorRadius d (i+1) ∈ Set.Icc lo hi := ⟨by omega, by omega⟩
  have hright₀ : c + mirrorRadius d i ∈ Set.Icc lo hi := ⟨by omega, by omega⟩
  have hright₁ : c + mirrorRadius d (i+1) ∈ Set.Icc lo hi := ⟨by omega, by omega⟩
  have hL := mirror_pair_outward (c:=c) (d:=d) (i:=i) hp hd (by omega) (by omega)
  have hH := mirror_pair_outward (c:=c) (d:=d) (i:=i+1) hp hd hl hh
  have hg := mirror_neighbor_sign (c:=c) (d:=d) hp hd i hl hh
  obtain h | h := lt_or_gt_of_ne (show p (c + mirrorRadius d i) ≠ p (c + mirrorRadius d (i+1)) from
    fun he => (show c + mirrorRadius d i ≠ c + mirrorRadius d (i+1) by omega)
      (hinj hright₀ hright₁ he))
  · exact ⟨fun t => t.trans h, fun t => hL.mp ((hH.mpr t).trans (hg.mpr h))⟩
  · have hrev : p (c - mirrorRadius d i) < p (c - mirrorRadius d (i+1)) := by
      refine lt_of_le_of_ne (le_of_not_gt (fun hc => lt_asymm h (hg.mp hc))) ?_
      exact fun he => (show c - mirrorRadius d i ≠ c - mirrorRadius d (i+1) by omega)
        (hinj hleft₀ hleft₁ he)
    exact ⟨fun t => hH.mp ((hL.mpr t).trans hrev), fun t => t.trans h⟩

/-- Phase-blind mirror flooding across all intervening admissible distances. -/
theorem mirror_outward_flood (hp : APFree (Set.Icc lo hi) p)
    (hinj : Set.InjOn p (Set.Icc lo hi)) {c d : ℤ} (hd : 0 < d) {i j : ℕ}
    (hli : lo ≤ c - mirrorRadius d i) (hhi : c + mirrorRadius d i ≤ hi)
    (hlj : lo ≤ c - mirrorRadius d j) (hhj : c + mirrorRadius d j ≤ hi) :
    p c < p (c + mirrorRadius d i) ↔ p c < p (c + mirrorRadius d j) := by
  have lift (k : ℕ) (hkl : lo ≤ c - mirrorRadius d k) (hkh : c + mirrorRadius d k ≤ hi) :
      p c < p (c + mirrorRadius d 0) ↔ p c < p (c + mirrorRadius d k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hm : mirrorRadius d k ≤ mirrorRadius d (k+1) := mirrorRadius_mono hd (Nat.le_succ k)
      change lo ≤ c - mirrorRadius d (k+1) at hkl
      change c + mirrorRadius d (k+1) ≤ hi at hkh
      exact (ih (by omega) (by omega)).trans (mirror_outward_step hp hinj hd k hkl hkh)
  exact (lift i hli hhi).symm.trans (lift j hlj hhj)

theorem mirror_inward_flood (hp : APFree (Set.Icc lo hi) p)
    (hinj : Set.InjOn p (Set.Icc lo hi)) {c d : ℤ} (hd : 0 < d) {i j : ℕ}
    (hli : lo ≤ c - mirrorRadius d i) (hhi : c + mirrorRadius d i ≤ hi)
    (hlj : lo ≤ c - mirrorRadius d j) (hhj : c + mirrorRadius d j ≤ hi) :
    p (c + mirrorRadius d i) < p c ↔ p (c + mirrorRadius d j) < p c := by
  let q : ℤ → αᵒᵈ := p
  have hq : APFree (Set.Icc lo hi) q := by
    intro a b c' ha hb hc hab hbc hac
    rcases hp ha hb hc hab hbc hac with hh | hh
    · exact Or.inr hh
    · exact Or.inl hh
  exact mirror_outward_flood hq hinj hd hli hhi hlj hhj

end Flood

section Reach

variable {α : Type*} [LinearOrder α] {lo hi : ℤ} {p : ℤ → α}

/-- Expose the flood as a comparison with either member of an admissible mirror pair. -/
theorem mirror_outward_any (hp : APFree (Set.Icc lo hi) p)
    (hinj : Set.InjOn p (Set.Icc lo hi)) {c d a b : ℤ} (hd : 0 < d)
    (ha : a ∈ Set.Icc lo hi) (ha' : 2*c-a ∈ Set.Icc lo hi)
    (hb : b ∈ Set.Icc lo hi) (hb' : 2*c-b ∈ Set.Icc lo hi)
    (hra : (a-c) % (2*d) = d) (hrb : (b-c) % (2*d) = d) :
    p c < p a ↔ p c < p b := by
  have hparam (v : ℤ) (h : v % (2*d) = d) :
      ∃ i : ℕ, v = mirrorRadius d i ∨ v = -mirrorRadius d i := by
    let k := v / (2*d)
    have hv : d + (2*d)*k = v := by
      simpa only [h] using Int.emod_add_mul_ediv v (2*d)
    by_cases hk : 0 ≤ k
    · use k.toNat
      left
      unfold mirrorRadius
      rw [Int.toNat_of_nonneg hk]
      exact hv.symm
    · have hk' : 0 ≤ -k-1 := by omega
      use (-k-1).toNat
      right
      unfold mirrorRadius
      rw [Int.toNat_of_nonneg hk']
      nlinarith only [hv]
  obtain ⟨i, hi'⟩ := hparam (a-c) hra
  obtain ⟨j, hj'⟩ := hparam (b-c) hrb
  have hview (x : ℤ) (hx : x ∈ Set.Icc lo hi) (hm : 2*c-x ∈ Set.Icc lo hi) (k : ℕ)
      (hk : x-c = mirrorRadius d k ∨ x-c = -mirrorRadius d k) :
      lo ≤ c - mirrorRadius d k ∧ c + mirrorRadius d k ≤ hi ∧
      (p c < p x ↔ p c < p (c + mirrorRadius d k)) := by
    rcases hx with ⟨hx₁, hx₂⟩
    rcases hm with ⟨hm₁, hm₂⟩
    rcases hk with hk | hk
    · have he : x = c + mirrorRadius d k := by omega
      exact ⟨by omega, by omega, by rw [he]⟩
    · have he : x = c - mirrorRadius d k := by omega
      rw [he]
      exact ⟨by omega, by omega, mirror_pair_outward hp hd (by omega) (by omega)⟩
  obtain ⟨hla, hha, hpa⟩ := hview a ha ha' i hi'
  obtain ⟨hlb, hhb, hpb⟩ := hview b hb hb' j hj'
  exact hpa.trans ((mirror_outward_flood hp hinj hd hla hha hlb hhb).trans hpb.symm)

theorem mirror_inward_any (hp : APFree (Set.Icc lo hi) p)
    (hinj : Set.InjOn p (Set.Icc lo hi)) {c d a b : ℤ} (hd : 0 < d)
    (ha : a ∈ Set.Icc lo hi) (ha' : 2*c-a ∈ Set.Icc lo hi)
    (hb : b ∈ Set.Icc lo hi) (hb' : 2*c-b ∈ Set.Icc lo hi)
    (hra : (a-c) % (2*d) = d) (hrb : (b-c) % (2*d) = d) :
    p a < p c ↔ p b < p c := by
  let q : ℤ → αᵒᵈ := p
  have hq : APFree (Set.Icc lo hi) q := by
    intro a' b' c' ha' hb' hc' hab hbc hac
    rcases hp ha' hb' hc' hab hbc hac with hh | hh
    · exact Or.inr hh
    · exact Or.inl hh
  exact mirror_outward_any hq hinj hd ha ha' hb hb' hra hrb

end Reach

section Core

variable {α : Type*} [LinearOrder α] {p : ℤ → α}

/-- The open-closed block of Kasel, written as a closed integer interval. -/
def kaselBlock (M : ℤ) : Set ℤ := Set.Icc (M+1) (2*M)

private theorem odd_edge (M : ℤ) (hM : 12 ≤ M) (hmod : M % 4 = 0)
    (hp : APFree (kaselBlock M) p)
    (x : ℤ) (hx₁ : M+1 ≤ x) (hx₂ : x+2 ≤ 2*M) (hodd : x % 2 = 1) :
    (p x < p (x+2)) ↔ ((x % 4 = 3) ↔ p (M+3) < p (M+5)) := by
  let N := (M/2-1).toNat
  have hN : (N : ℤ) = M/2-1 := Int.toNat_of_nonneg (by omega)
  have hmem (i : ℕ) (hi : i ≤ N) : (M+1) + 2*(i : ℤ) ∈ kaselBlock M := by
    have hc : (i : ℤ) ≤ N := by exact_mod_cast hi
    change M+1 ≤ (M+1)+2*(i : ℤ) ∧ (M+1)+2*(i : ℤ) ≤ 2*M
    omega
  let i := ((x-M-1)/2).toNat
  have hi : (i : ℤ) = (x-M-1)/2 := Int.toNat_of_nonneg (by omega)
  have hiN : i < N := by omega
  have hi0 : (M+1) + 2*(i : ℤ) = x := by omega
  have hi1 : (M+1) + 2*((i+1 : ℕ) : ℤ) = x+2 := by omega
  have h₀ := ladder_phase hp (M+1) 2 (by omega) N hmem 1 (by omega)
  have h₁ := ladder_phase hp (M+1) 2 (by omega) N hmem i hiN
  rw [hi0, hi1] at h₁
  have hpar : i%2 = 0 ↔ ¬ x%4=3 := by omega
  have hs : (p (M+3) < p (M+5)) ↔ ¬ p (M+1) < p (M+1+2) := by
    have z1 : M+1+2*(↑(1 : ℕ) : ℤ) = M+3 := by omega
    have z2 : M+1+2*(↑(1+1 : ℕ) : ℤ) = M+5 := by omega
    rw [z1, z2] at h₀
    simpa only [Nat.reduceMod, Nat.reduceEqDiff, false_iff] using h₀
  rw [hpar] at h₁
  by_cases hc : x%4=3 <;> by_cases hf : p (M+1) < p (M+1+2) <;> tauto

private theorem earlier_of_not {M x y : ℤ} (hinj : Set.InjOn p (kaselBlock M))
    (hx : x ∈ kaselBlock M) (hy : y ∈ kaselBlock M) (hne : x ≠ y)
    (h : ¬ p x < p y) : p y < p x := by
  exact lt_of_le_of_ne (le_of_not_gt h) (fun he => hne (hinj hx hy he.symm))

/-- Kasel Theorem 27 at the scales used in the note: A₂ and A₃ fix the odd phase. -/
theorem kasel_layer_one (M : ℤ) (hM : 16 ≤ M) (hmod : M % 8 = 0)
    (hp : APFree (kaselBlock M) p) (hinj : Set.InjOn p (kaselBlock M))
    (A₂ : p (2*M-3) < p (M+6)) (A₃ : p (2*M-10) < p (M+3)) :
    p (M+5) < p (M+3) ∧ p (2*M-3) < p (2*M-5) := by
  have hmod4 : M % 4 = 0 := by omega
  let c := 3*M/2
  have hc : 2*c = 3*M := by dsimp [c]; omega
  have hc4 : c % 4 = 0 := by omega
  have hh {x : ℤ} (h₁ : M+1 ≤ x) (h₂ : x ≤ 2*M) : x ∈ kaselBlock M := ⟨h₁,h₂⟩
  have hb3 : M+3 ∈ kaselBlock M := hh (by omega) (by omega)
  have hb5 : M+5 ∈ kaselBlock M := hh (by omega) (by omega)
  have ht3 : 2*M-3 ∈ kaselBlock M := hh (by omega) (by omega)
  have ht5 : 2*M-5 ∈ kaselBlock M := hh (by omega) (by omega)
  have hcen : c ∈ kaselBlock M := hh (by omega) (by omega)
  have hn : ¬p (M+3) < p (M+5) := by
    intro hPhase
    obtain hpol | hpol := lt_or_gt_of_ne (show p (2*M-5) ≠ p c from
      fun he => (show 2*M-5 ≠ c by omega) (hinj ht5 hcen he))
    · have hseed : p (c+3) < p (c+1) := by
        have he := odd_edge M (by omega) hmod4 hp (c+1) (by omega) (by omega) (by omega)
        apply earlier_of_not hinj (hh (by omega) (by omega)) (hh (by omega) (by omega)) (by omega)
        intro h
        have hc' : (c+1)+2 = c+3 := by omega
        rw [hc'] at he
        exact (show (c+1)%4 ≠ 3 by omega) ((he.mp h).mpr hPhase)
      have hb3c : p (M+3) < p (c+1) :=
        (mirror_inward_any (c:=c+1) (d:=2) hp hinj (by omega)
          (a:=c+3) (b:=M+3) (hh (by omega) (by omega)) (hh (by omega) (by omega))
          hb3 (hh (by omega) (by omega)) (by omega) (by omega)).mp hseed
      have hc1 : p (c+1) < p c :=
        (mirror_inward_any (c:=c) (d:=1) hp hinj (by omega)
          (a:=2*M-5) (b:=c+1) ht5 (hh (by omega) (by omega))
          (hh (by omega) (by omega)) (hh (by omega) (by omega)) (by omega) (by omega)).mp hpol
      have htop : p (c+1) < p (2*M-10) :=
        (mirror_outward_any (c:=c+1) (d:=1) hp hinj (by omega)
          (a:=c) (b:=2*M-10) hcen (hh (by omega) (by omega))
          (hh (by omega) (by omega)) (hh (by omega) (by omega)) (by omega) (by omega)).mp hc1
      exact lt_irrefl _ (hb3c.trans (htop.trans A₃))
    · have hseed : p (c-1) < p (c+1) := by
        have he := odd_edge M (by omega) hmod4 hp (c-1) (by omega) (by omega) (by omega)
        have hc' : (c-1)+2 = c+1 := by omega
        rw [hc'] at he
        exact he.mpr (iff_of_true (by omega) hPhase)
      have hct : p (c-1) < p (2*M-3) :=
        (mirror_outward_any (c:=c-1) (d:=2) hp hinj (by omega)
          (a:=c+1) (b:=2*M-3) (hh (by omega) (by omega)) (hh (by omega) (by omega))
          ht3 (hh (by omega) (by omega)) (by omega) (by omega)).mp hseed
      have hc1 : p c < p (c-1) :=
        (mirror_outward_any (c:=c) (d:=1) hp hinj (by omega)
          (a:=2*M-5) (b:=c-1) ht5 (hh (by omega) (by omega))
          (hh (by omega) (by omega)) (hh (by omega) (by omega)) (by omega) (by omega)).mp hpol
      have hbot : p (M+6) < p (c-1) :=
        (mirror_inward_any (c:=c-1) (d:=1) hp hinj (by omega)
          (a:=c) (b:=M+6) hcen (hh (by omega) (by omega))
          (hh (by omega) (by omega)) (hh (by omega) (by omega)) (by omega) (by omega)).mp hc1
      exact lt_irrefl _ (hct.trans (A₂.trans hbot))
  refine ⟨earlier_of_not hinj hb3 hb5 (by omega) hn, ?_⟩
  apply earlier_of_not hinj ht5 ht3 (by omega)
  intro h
  have he := odd_edge M (by omega) hmod4 hp (2*M-5) (by omega) (by omega) (by omega)
  have hx : (2*M-5)+2 = 2*M-3 := by omega
  rw [hx] at he
  exact hn ((he.mp h).mp (by omega))

/-- Kasel Theorem 28, the phase flip, with the original three guards. -/
theorem kasel_flip (M : ℤ) (hM : 16 ≤ M) (hmod : M % 8 = 0)
    (hp : APFree (kaselBlock M) p) (hinj : Set.InjOn p (kaselBlock M))
    (A₂ : p (2*M-3) < p (M+6)) (A₃ : p (2*M-10) < p (M+3))
    (hPhase : p (M+5) < p (M+3)) (A₁ : p (2*M-5) < p (M+5)) : False := by
  have hmod4 : M % 4 = 0 := by omega
  let c := 3*M/2
  have hc : 2*c = 3*M := by dsimp [c]; omega
  have hc4 : c % 4 = 0 := by omega
  have hh {x : ℤ} (h₁ : M+1 ≤ x) (h₂ : x ≤ 2*M) : x ∈ kaselBlock M := ⟨h₁,h₂⟩
  have hb3 : M+3 ∈ kaselBlock M := hh (by omega) (by omega)
  have hb5 : M+5 ∈ kaselBlock M := hh (by omega) (by omega)
  have ht3 : 2*M-3 ∈ kaselBlock M := hh (by omega) (by omega)
  have ht5 : 2*M-5 ∈ kaselBlock M := hh (by omega) (by omega)
  have hcen : c ∈ kaselBlock M := hh (by omega) (by omega)
  have hf : ¬ p (M+3) < p (M+5) := lt_asymm hPhase
  obtain hpol | hpol := lt_or_gt_of_ne (show p (2*M-5) ≠ p c from
    fun he => (show 2*M-5 ≠ c by omega) (hinj ht5 hcen he))
  · have hc1 : p (c-1) < p c :=
      (mirror_inward_any (c:=c) (d:=1) hp hinj (by omega)
        (a:=2*M-5) (b:=c-1) ht5 (hh (by omega) (by omega))
        (hh (by omega) (by omega)) (hh (by omega) (by omega)) (by omega) (by omega)).mp hpol
    have htop : p (c-1) < p (2*M-10) :=
      (mirror_outward_any (c:=c-1) (d:=1) hp hinj (by omega)
        (a:=c) (b:=2*M-10) hcen (hh (by omega) (by omega))
        (hh (by omega) (by omega)) (hh (by omega) (by omega)) (by omega) (by omega)).mp hc1
    have hct : p (c-1) < p (2*M-5) :=
      (hp.midpoint_before_iff hb3 (hh (by omega) (by omega)) ht5 (by omega) (by omega)
        (by omega)).mp (htop.trans A₃)
    have hseed : p (c+1) < p (c-1) := by
      have he := odd_edge M (by omega) hmod4 hp (c-1) (by omega) (by omega) (by omega)
      have hx : (c-1)+2 = c+1 := by omega
      rw [hx] at he
      apply earlier_of_not hinj (hh (by omega) (by omega)) (hh (by omega) (by omega)) (by omega)
      intro h
      exact hf ((he.mp h).mp (by omega))
    have hbot : p (M+5) < p (c-1) :=
      (mirror_inward_any (c:=c-1) (d:=2) hp hinj (by omega)
        (a:=c+1) (b:=M+5) (hh (by omega) (by omega)) (hh (by omega) (by omega))
        hb5 (hh (by omega) (by omega)) (by omega) (by omega)).mp hseed
    exact lt_irrefl _ (hbot.trans (hct.trans A₁))
  · have hc1 : p c < p (c+1) :=
      (mirror_outward_any (c:=c) (d:=1) hp hinj (by omega)
        (a:=2*M-5) (b:=c+1) ht5 (hh (by omega) (by omega))
        (hh (by omega) (by omega)) (hh (by omega) (by omega)) (by omega) (by omega)).mp hpol
    have hbot : p (M+6) < p (c+1) :=
      (mirror_inward_any (c:=c+1) (d:=1) hp hinj (by omega)
        (a:=c) (b:=M+6) hcen (hh (by omega) (by omega))
        (hh (by omega) (by omega)) (hh (by omega) (by omega)) (by omega) (by omega)).mp hc1
    have hbc : p (M+5) < p (c+1) :=
      (hp.endpoints_before_iff hb5 (hh (by omega) (by omega)) ht3 (by omega) (by omega)
        (by omega)).mpr (A₂.trans hbot)
    have hseed : p (c+1) < p (c+3) := by
      have he := odd_edge M (by omega) hmod4 hp (c+1) (by omega) (by omega) (by omega)
      have hx : (c+1)+2 = c+3 := by omega
      rw [hx] at he
      exact he.mpr (iff_of_false (by omega) hf)
    have hct : p (c+1) < p (2*M-5) :=
      (mirror_outward_any (c:=c+1) (d:=2) hp hinj (by omega)
        (a:=c+3) (b:=2*M-5) (hh (by omega) (by omega)) (hh (by omega) (by omega))
        ht5 (hh (by omega) (by omega)) (by omega) (by omega)).mp hseed
    exact lt_irrefl _ (hct.trans (A₁.trans hbc))

/-- Kasel Theorem 22, as quoted by TeX thm:kasel: M ≥ 16, 0 mod 8, exactly A₁/A₂/A₃. -/
theorem kasel_three_guard_core (M : ℤ) (hM : 16 ≤ M) (hmod : M % 8 = 0)
    (hp : APFree (kaselBlock M) p) (hinj : Set.InjOn p (kaselBlock M))
    (A₁ : p (2*M-5) < p (M+5)) (A₂ : p (2*M-3) < p (M+6))
    (A₃ : p (2*M-10) < p (M+3)) : False :=
  kasel_flip M hM hmod hp hinj A₂ A₃ (kasel_layer_one M hM hmod hp hinj A₂ A₃).1 A₁

end Core

end ResidueDeficits

#print axioms ResidueDeficits.kasel_three_guard_core
