import Erdos197.Interval

namespace ResidueDeficits

/-- Kasel's finite-anchor orbit obstruction, at the exact strength used by the paper. -/
theorem no_finite_anchor_orbit {S F : Set ℤ} (hS : ThreePermutable S)
    (hF : F.Finite) (hFS : F ⊆ S) (u f : ℕ → ℤ)
    (hu : StrictMono u) (huS : ∀ n, u n ∈ S) (hf : ∀ n, f n ∈ F)
    (hstep : ∀ n, u (n+1) = 2*u n-f n) : False := by
  obtain ⟨_, _, p, hpinj, hfree⟩ := hS
  obtain ⟨B,hB⟩ := (hF.image p).bddAbove
  obtain ⟨X,hX⟩ := positions_bounded p hpinj B
  have hbig : ∃ n, X < u n := by
    by_contra! hno
    have hinf : (Set.range u).Infinite := Set.infinite_range_of_injective hu.injective
    apply hinf ((Set.finite_Icc (u 0) X).subset ?_)
    rintro _ ⟨i,rfl⟩
    exact ⟨hu.monotone (Nat.zero_le i), hno i⟩
  obtain ⟨N,hN⟩ := hbig
  have hdecr (n : ℕ) (hn : N ≤ n) : p (u (n+1)) < p (u n) := by
    have hinc : u n < u (n+1) := hu (Nat.lt_succ_self n)
    have ha : f n < u n := by have := hstep n; omega
    have he : f n + u (n+1) = 2*u n := by have := hstep n; omega
    have hbefore : p (f n) < p (u n) :=
      (hB ⟨f n, hf n, rfl⟩).trans_lt (hX (u n) (huS n) (hN.trans_le (hu.monotone hn)))
    exact (hfree.endpoints_before_iff (hFS (hf n)) (huS n) (huS (n+1)) ha hinc he).mp hbefore
  have hp (k : ℕ) : p (u (N+k)) + k ≤ p (u N) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hdecr (N+k) (by omega)
      change p (u (N+(k+1))) + (k+1) ≤ p (u N)
      have hadd : N+(k+1) = N+k+1 := (Nat.add_assoc N k 1).symm
      rw [hadd]
      omega
  have h := hp (p (u N)+1)
  omega

/-- The ray piercing conclusion: omissions are cofinal in every anchored dyadic ray. -/
theorem dyadic_ray_piercing {S : Set ℤ} (hS : ThreePermutable S)
    {a d : ℤ} (ha : a ∈ S) (hd : 1 ≤ d) :
    ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ a+(2:ℤ)^k*d ∉ S := by
  intro K
  by_contra! hc
  let u (j : ℕ) := a+(2:ℤ)^(K+j)*d
  have hu : StrictMono u := by
    apply strictMono_nat_of_lt_succ
    intro j
    have hp : 0 < (2:ℤ)^(K+j) := by positivity
    have hm : 0 < (2:ℤ)^(K+j)*d := mul_pos hp (by omega)
    change a+(2:ℤ)^(K+j)*d < a+(2:ℤ)^(K+(j+1))*d
    have he : K+(j+1) = K+j+1 := by omega
    rw [he, pow_succ]
    nlinarith only [hm]
  apply no_finite_anchor_orbit hS (F:={a}) (Set.finite_singleton a)
    (Set.singleton_subset_iff.mpr ha) u (fun _ => a) hu
  · exact fun n => hc (K+n) (by omega)
  · simp
  · intro n
    change a+(2:ℤ)^(K+(n+1))*d = 2*(a+(2:ℤ)^(K+n)*d)-a
    have he : K+(n+1) = K+n+1 := by omega
    rw [he, pow_succ]
    ring

end ResidueDeficits

#print axioms ResidueDeficits.no_finite_anchor_orbit
#print axioms ResidueDeficits.dyadic_ray_piercing
