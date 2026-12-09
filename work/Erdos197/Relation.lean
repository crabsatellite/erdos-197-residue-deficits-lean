import Erdos197.Consequences
import Erdos197.Lopez
import Erdos197.Sharpness
import Mathlib.Data.Real.Archimedean

namespace ResidueDeficits

/-- The right-open-at-bottom dyadic block as written in the relation section. -/
noncomputable def dyadicMissing (S : Set ℤ) (q r : ℤ) (t : ℕ) : Finset ℤ := by
  classical
  exact (missingPoints S q r (2^t)).erase (2^t)

theorem dyadic_missing_spec {S : Set ℤ} {q r n : ℤ} {t : ℕ} :
    n ∈ dyadicMissing S q r t ↔ (2:ℤ)^t < n ∧ n ≤ 2^(t+1) ∧ (n-r)%q=0 ∧ n∉S := by
  unfold dyadicMissing
  rw [Finset.mem_erase,mem_missingPoints,pow_succ]
  constructor
  · exact fun ⟨hne,hl,hr,hq,hs⟩ => ⟨by omega,by omega,hq,hs⟩
  · exact fun ⟨hl,hr,hq,hs⟩ => ⟨by omega,hl.le,by omega,hq,hs⟩

theorem dyadic_add_endpoint_bound (S : Set ℤ) (q r : ℤ) (t : ℕ) :
    deficit S q r (2^t) ≤ (dyadicMissing S q r t).card+1 := by
  classical
  unfold deficit dyadicMissing
  by_cases h : (2:ℤ)^t ∈ missingPoints S q r (2^t)
  · have he := Finset.card_erase_add_one h
    omega
  · rw [Finset.erase_eq_of_notMem h]
    omega

/-- Unconditional bounded-deficit result for dyadic B(t), including all fixed residues. -/
theorem dyadic_deficit_eventually_gt {S : Set ℤ} (hS : ThreePermutable S) (q r : ℤ)
    (hq : 1 ≤ q) (C : ℕ) : ∃ N : ℕ, ∀ t : ℕ, N ≤ t → C < (dyadicMissing S q r t).card := by
  obtain ⟨X,hX⟩ := residue_deficit_eventually_gt hS q r hq (C+1)
  refine ⟨X.toNat, fun t ht => ?_⟩
  have hp : X ≤ (2:ℤ)^t := by
    have hn := Nat.lt_two_pow_self (n:=t)
    have hp' : (t:ℤ) < (2:ℤ)^t := by exact_mod_cast hn
    omega
  have hclos := hX _ hp
  have hbound := dyadic_add_endpoint_bound S q r t
  omega

/-- Complete residue occupancy in B(t) eventually fails, for arbitrary positive moduli. -/
theorem dyadic_complete_class_obstruction {S : Set ℤ} (hS : ThreePermutable S) (q r : ℤ)
    (hq : 1 ≤ q) : ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
      ∃ n : ℤ, (2:ℤ)^t < n ∧ n ≤ 2^(t+1) ∧ (n-r)%q = 0 ∧ n ∉ S := by
  obtain ⟨N,hN⟩ := dyadic_deficit_eventually_gt hS q r hq 0
  refine ⟨N, fun t ht => ?_⟩
  obtain ⟨n,hn⟩ := Finset.card_pos.mp (hN t ht)
  exact ⟨n,dyadic_missing_spec.mp hn⟩

/-- Both colours eventually occur unboundedly often in each fixed residue of B(t). -/
theorem dyadic_two_colour_mixing {A B : Set ℤ}
    (hA : ThreePermutable A) (hB : ThreePermutable B)
    (hAB : ∀ n : ℤ, 0 < n → (n ∈ A ↔ n ∉ B))
    (q r : ℤ) (hq : 1 ≤ q) (C : ℕ) :
    ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
      C < (dyadicMissing B q r t).card ∧ C < (dyadicMissing A q r t).card ∧
      (∀ n : ℤ, (2:ℤ)^t < n → n ≤ 2^(t+1) → (n-r)%q=0 →
        (n ∈ dyadicMissing B q r t ↔ n∈A) ∧ (n ∈ dyadicMissing A q r t ↔ n∈B)) := by
  obtain ⟨N₁,h₁⟩ := dyadic_deficit_eventually_gt hA q r hq C
  obtain ⟨N₂,h₂⟩ := dyadic_deficit_eventually_gt hB q r hq C
  refine ⟨max N₁ N₂, fun t ht => ⟨h₂ t (by omega),h₁ t (by omega),?_⟩⟩
  intro n hn hl hq
  have hp : 0 < (2:ℤ)^t := by positivity
  have he := hAB n (hp.trans hn)
  simp only [dyadic_missing_spec, hn, hl, hq, true_and]
  tauto

/-- Exact rounding calculation given for the cited alternative complete-interval route. -/
theorem lopez_complete_class_rounding {T w q : ℤ} (hq : 1 ≤ q) (hw : 8*q ≤ w) :
    let M := (T-w+q-1)/q
    T ≤ w+M*q ∧ w+M*q ≤ T+q-1 ∧ w+(2*M+6)*q ≤ 2*T+8*q-w-2 ∧
      2*T+8*q-w-2 ≤ 2*T-2 := by
  let M := (T-w+q-1)/q
  have hh := Int.emod_add_mul_ediv (T-w+q-1) q
  change (T-w+q-1)%q + q*M = T-w+q-1 at hh
  have hp := Int.emod_lt_of_pos (T-w+q-1) (by omega : 0 < q)
  have h0 := Int.emod_nonneg (T-w+q-1) (by omega : q ≠ 0)
  change T ≤ w+M*q ∧ w+M*q ≤ T+q-1 ∧ w+(2*M+6)*q ≤ 2*T+8*q-w-2 ∧
      2*T+8*q-w-2 ≤ 2*T-2
  rw [mul_comm M q, add_mul, mul_assoc 2 M q, mul_comm M q, mul_comm 6 q]
  omega


/-- The rounded affine window fits in the stricter interval [T, 2T−2].
This is the application of the display on TeX line 374; the tighter endpoint is
needed for T = 2^t+1 in an open-left dyadic block. -/
theorem lopez_rounded_affine_window {T w q k : ℤ} (hq : 1 ≤ q) (hw : 8*q ≤ w)
    (hk : k ∈ Set.Icc ((T-w+q-1)/q) (2*((T-w+q-1)/q)+6)) :
    w+q*k ∈ Set.Icc T (2*T-2) := by
  let M := (T-w+q-1)/q
  have h := lopez_complete_class_rounding (T := T) hq hw
  change T ≤ w+M*q ∧ w+M*q ≤ T+q-1 ∧ w+(2*M+6)*q ≤ 2*T+8*q-w-2 ∧
    2*T+8*q-w-2 ≤ 2*T-2 at h
  have hL := mul_le_mul_of_nonneg_left hk.1 (show 0 ≤ q by omega)
  have hR := mul_le_mul_of_nonneg_left hk.2 (show 0 ≤ q by omega)
  change q*M ≤ q*k at hL
  change q*k ≤ q*(2*M+6) at hR
  exact ⟨by rw [mul_comm q M] at hL; omega,
    by rw [mul_comm q (2*M+6)] at hR; omega⟩

/-- A large complete class supplies the two adjacent anchors in that same class.
The tighter [T,2T−2] form also applies to a dyadic block with its left endpoint removed. -/
theorem lopez_complete_class_seed_anchors {S : Set ℤ} {q r T : ℤ}
    (hq : 1 ≤ q) (hT : 8*q ≤ T)
    (hfull : ∀ n ∈ Set.Icc T (2*T-2), (n-r)%q = 0 → n ∈ S) :
    ∃ w : ℤ, 8*q ≤ w ∧ w ∈ Set.Icc T (2*T-2) ∧ w+q ∈ Set.Icc T (2*T-2) ∧
      (w-r)%q = 0 ∧ w ∈ S ∧ w+q ∈ S := by
  let w := T + (r-T)%q
  have hR0 := Int.emod_nonneg (r-T) (by omega : q ≠ 0)
  have hRq := Int.emod_lt_of_pos (r-T) (by omega : 0 < q)
  have hw : w ∈ Set.Icc T (2*T-2) := ⟨by dsimp [w]; omega, by dsimp [w]; omega⟩
  have hwq : w+q ∈ Set.Icc T (2*T-2) := ⟨by dsimp [w]; omega, by dsimp [w]; omega⟩
  have hr : (w-r)%q = 0 := by
    have e := Int.emod_add_mul_ediv (r-T) q
    have rw' : w-r = q*(-((r-T)/q)) := by dsimp [w]; rw [mul_neg]; omega
    rw [rw', Int.mul_emod_right]
  have hrq : (w+q-r)%q = 0 := by
    have e : w+q-r = (w-r)+q := by omega
    rwa [e, Int.add_emod_right]
  exact ⟨w, hT.trans hw.1, hw, hwq, hr, hfull w hw hr, hfull (w+q) hwq hrq⟩

/-- Once anchors have been fixed, large windows cannot be complete: the actual
Lopez witness gives finite affine scales, and rounding forces the chosen scale above
their common bound. This deliberately does not use the main bounded-deficit theorem. -/
theorem lopez_complete_class_after_fixed_anchors {S : Set ℤ} {p : ℤ → ℕ} {q r w : ℤ}
    (hinj : Set.InjOn p S) (hfree : APFree S p) (hq : 1 ≤ q) (hw : 8*q ≤ w)
    (hr : (w-r)%q = 0) (hwS : w ∈ S) (hwqS : w+q ∈ S) :
    ∃ X : ℤ, ∀ T ≥ X, ∃ n ∈ Set.Icc T (2*T-2), (n-r)%q = 0 ∧ n ∉ S := by
  obtain ⟨B, hB⟩ := (lopez_fixed_anchor_windows_finite hinj hfree hq hwS hwqS).bddAbove
  let A := max 8 B
  refine ⟨w+q*A+1, fun T hT => ?_⟩
  by_contra! hfull
  let M := (T-w+q-1)/q
  have hL : T ≤ w+q*M := by
    have hh := (lopez_complete_class_rounding (T := T) hq hw).1
    simpa only [M, mul_comm q] using hh
  have hMA : A < M := by
    by_contra! hMA
    have hm := mul_le_mul_of_nonneg_left hMA (show 0 ≤ q by omega)
    omega
  have hM : 8 ≤ M := (le_max_left _ _).trans hMA.le
  have hX : ∀ k ∈ Set.Icc M (2*M+6), w+q*k ∈ S := by
    intro k hk
    have hk' := lopez_rounded_affine_window hq hw hk
    have hr' : (w+q*k-r)%q = 0 := by
      have e : w+q*k-r = (w-r)+q*k := by ring
      rwa [e, Int.add_mul_emod_self_left]
    exact hfull _ hk' hr'
  exact (not_le_of_gt ((le_max_right _ _).trans_lt hMA)) (hB ⟨hM,hX⟩)

/-- The full alternate argument for the complete class, including the seed window,
the fixed anchors, the rounded affine windows and the finite-predecessor bound. -/
theorem lopez_complete_class_eventually_missing {S : Set ℤ} (hS : ThreePermutable S)
    (q r : ℤ) (hq : 1 ≤ q) :
    ∃ X : ℤ, ∀ T ≥ X, ∃ n ∈ Set.Icc T (2*T-2), (n-r)%q = 0 ∧ n ∉ S := by
  obtain ⟨_, _, p, hinj, hfree⟩ := hS
  by_cases hseed : ∃ T ≥ 8*q, ∀ n ∈ Set.Icc T (2*T-2), (n-r)%q = 0 → n ∈ S
  · obtain ⟨T, hT, hfull⟩ := hseed
    obtain ⟨w, hw, _, _, hr, hwS, hwqS⟩ := lopez_complete_class_seed_anchors hq hT hfull
    exact lopez_complete_class_after_fixed_anchors hinj hfree hq hw hr hwS hwqS
  · push Not at hseed
    exact ⟨8*q, hseed⟩

/-- The exact inclusive doubling interval of the manuscript's complete-class case. -/
theorem lopez_complete_class_closed_doubling {S : Set ℤ} (hS : ThreePermutable S)
    (q r : ℤ) (hq : 1 ≤ q) :
    ∃ X : ℤ, ∀ T ≥ X, ∃ n ∈ Set.Icc T (2*T), (n-r)%q = 0 ∧ n ∉ S := by
  obtain ⟨X,hX⟩ := lopez_complete_class_eventually_missing hS q r hq
  refine ⟨X, fun T hT => ?_⟩
  obtain ⟨n, hn, hn'⟩ := hX T hT
  exact ⟨n, ⟨hn.1, hn.2.trans (by omega)⟩, hn'⟩

/-- The same Lopez proof in the actual open-left dyadic block, taking T = 2^t+1. -/
theorem lopez_complete_class_dyadic {S : Set ℤ} (hS : ThreePermutable S)
    (q r : ℤ) (hq : 1 ≤ q) :
    ∃ N : ℕ, ∀ t ≥ N,
      ∃ n ∈ Set.Ioc ((2:ℤ)^t) (2^(t+1)), (n-r)%q = 0 ∧ n ∉ S := by
  obtain ⟨X,hX⟩ := lopez_complete_class_eventually_missing hS q r hq
  refine ⟨X.toNat, fun t ht => ?_⟩
  have ht' : (t:ℤ) < (2:ℤ)^t := by exact_mod_cast Nat.lt_two_pow_self (n := t)
  obtain ⟨n, hn, hn'⟩ := hX ((2:ℤ)^t+1) (by omega)
  refine ⟨n, ⟨by have := hn.1; omega, ?_⟩, hn'⟩
  rw [pow_succ]
  have := hn.2
  omega

/-- The exact real-valued meaning of o(T) along the terminal Geneson scales. -/
theorem geneson_terminal_ratio_real (q r : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      (deficit genesonSet q r (sharpT k (k+1)) : ℝ) < ε * (sharpT k (k+1) : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N+1, fun k hk => ?_⟩
  have hposI : 0 < sharpT k (k+1) := by
    have h := geneson_terminal_scale_ge_index k
    omega
  have hpos : 0 < (sharpT k (k+1) : ℝ) := by exact_mod_cast hposI
  have hD := geneson_terminal_ratio_tends_to_zero q r 1 (N+1) (by decide) k hk
  have hD' : (deficit genesonSet q r (sharpT k (k+1)) : ℝ) * (N+1) <
      (sharpT k (k+1) : ℝ) := by
    rw [Int.natCast_succ, Nat.cast_one, one_mul, mul_comm] at hD
    exact_mod_cast hD
  have hdiv := (lt_div_iff₀ (show (0:ℝ) < N+1 by positivity)).2 hD'
  exact hdiv.trans (by
    rw [div_eq_mul_inv, mul_comm]
    have hN' : (N+1:ℝ)⁻¹ < ε := by simpa only [one_div] using hN
    exact mul_lt_mul_of_pos_right hN' hpos)

/-- In particular the note's literal real ε strengthening is false. -/
theorem geneson_no_real_linear_deficit (q r : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ¬ (∃ X : ℤ, ∀ T : ℤ, X ≤ T → ε*(T:ℝ) ≤ (deficit genesonSet q r T : ℝ)) := by
  rintro ⟨X,hX⟩
  obtain ⟨N,hN⟩ := geneson_terminal_ratio_real q r hε
  let k := max X.toNat N
  have h := geneson_terminal_scale_ge_index k
  have hx : X ≤ sharpT k (k+1) := by
    have hk : X.toNat ≤ k := le_max_left _ _
    omega
  exact (not_lt_of_ge (hX _ hx)) (hN k (le_max_right _ _))

end ResidueDeficits

#print axioms ResidueDeficits.dyadic_deficit_eventually_gt
#print axioms ResidueDeficits.dyadic_complete_class_obstruction
#print axioms ResidueDeficits.dyadic_two_colour_mixing
#print axioms ResidueDeficits.lopez_complete_class_rounding
#print axioms ResidueDeficits.geneson_terminal_ratio_real
#print axioms ResidueDeficits.geneson_no_real_linear_deficit
