import Erdos197.Orbit
import Mathlib.Data.Nat.Bits
import Mathlib.Algebra.BigOperators.Ring.Finset
open scoped BigOperators
namespace ResidueDeficits

/-- Exactly k binary low digits, little-endian, padded with zeros as needed. -/
def bitPrefix : ℕ → ℕ → List Bool
  | 0, _ => []
  | k+1, n => n.bodd :: bitPrefix k n.div2

/-- A block of low digits and a positive high part concatenate without a carry. -/
theorem bits_join (k a d : ℕ) (ha : a < 2^k) (hd : 0 < d) :
    (2^k*d+a).bits = bitPrefix k a ++ d.bits := by
  induction k generalizing a with
  | zero =>
    simp at ha
    subst a
    simp [bitPrefix]
  | succ k ih =>
    have hp : 0 < 2^k*d := Nat.mul_pos (Nat.two_pow_pos _) hd
    have hn : 0 < 2^k*d+a.div2 := by omega
    have hde : 2*(2^k*d+a.div2) + a%2 = 2^(k+1)*d+a := by
      rw [pow_succ]
      have h := Nat.mod_add_div a 2
      rw [Nat.div2_val]
      nlinarith only [h]
    have ha' : a.div2 < 2^k := by
      rw [Nat.div2_val]
      rw [pow_succ] at ha
      omega
    rw [← hde]
    by_cases hb : a%2 = 0
    · have hb' : a.bodd = false := by
        have h := Nat.mod_two_of_bodd a
        rw [hb] at h
        cases hc : a.bodd
        · rfl
        · rw [hc] at h
          exact False.elim (Nat.zero_ne_one h)
      rw [hb, add_zero, Nat.bit0_bits _ hn.ne', ih a.div2 ha', bitPrefix, hb']
      rfl
    · have hb₁ : a%2 = 1 := by omega
      have hb' : a.bodd = true := by
        have h := Nat.mod_two_of_bodd a
        rw [hb₁] at h
        cases hc : a.bodd
        · rw [hc] at h
          exact False.elim (Nat.one_ne_zero h)
        · rfl
      rw [hb₁, Nat.bit1_bits, ih a.div2 ha', bitPrefix, hb']
      rfl

/-- A second count from the canonical expansion, so leading zeros are not counted. -/
def binaryZeroCount (n : ℕ) : ℕ := n.bits.count false

theorem bitPrefix_count_zero_small {k a : ℕ} (ha : a < 2^k) :
    (bitPrefix k a).count false + a.bits.count true = k := by
  induction k generalizing a with
  | zero =>
    simp at ha
    subst a
    simp [bitPrefix]
  | succ k ih =>
    have ha' : a.div2 < 2^k := by
      rw [Nat.div2_val]
      rw [pow_succ] at ha
      omega
    have hind := ih ha'
    by_cases hz : a = 0
    · subst a
      simp [bitPrefix] at hind ⊢
      omega
    · have he : a = Nat.bit a.bodd a.div2 := a.bit_bodd_div2.symm
      have hc : a.bits = a.bodd :: a.div2.bits := by
        have hv : (Nat.bit a.bodd a.div2).bits = a.bodd :: a.div2.bits := by
          apply Nat.bits_append_bit
          intro hdiv
          cases hbit : a.bodd
          · exact False.elim (hz (by rw [hdiv, hbit] at he; exact he))
          · rfl
        rw [← he] at hv
        exact hv
      rw [hc, bitPrefix]
      cases hh : a.bodd <;> simp <;> omega

theorem binaryZeroCount_high_bit {k a : ℕ} (ha : a < 2^k) :
    binaryZeroCount (2^k+a) + a.bits.count true = k := by
  have he := bits_join k a 1 ha (by omega)
  simp only [mul_one, Nat.one_bits] at he
  unfold binaryZeroCount
  rw [he, List.count_append]
  simpa using bitPrefix_count_zero_small ha

/-- Weighted sum with a prescribed origin on any low-to-high digit list. -/
def weightedBits (w : ℕ → ℤ) (k : ℕ) : List Bool → ℤ
  | [] => 0
  | b :: bs => (if b then w k else 0) + weightedBits w (k+1) bs

theorem bitPrefix_length (k a : ℕ) : (bitPrefix k a).length = k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp [bitPrefix, ih]

theorem weightedBits_append (w : ℕ → ℤ) (k : ℕ) (a b : List Bool) :
    weightedBits w k (a++b) =
      weightedBits w k a + weightedBits w (k+a.length) b := by
  induction a generalizing k with
  | nil => simp [weightedBits]
  | cons hd tl ih =>
    rw [List.cons_append, weightedBits, ih, weightedBits, List.length_cons]
    have he : k+1+tl.length = k+(tl.length+1) := by omega
    rw [he, add_assoc]

theorem weightedBits_prefix (w : ℕ → ℤ) (j k a : ℕ) (ha : a < 2^k) :
    weightedBits w j (bitPrefix k a) = weightedBits w j a.bits := by
  induction k generalizing j a with
  | zero =>
    simp at ha
    subst a
    rfl
  | succ k ih =>
    have ha' : a.div2 < 2^k := by
      rw [Nat.div2_val]
      rw [pow_succ] at ha
      omega
    by_cases hz : a = 0
    · subst a
      simpa [bitPrefix, weightedBits] using ih (j+1) 0 ha'
    · have he : a = Nat.bit a.bodd a.div2 := a.bit_bodd_div2.symm
      have hc : a.bits = a.bodd :: a.div2.bits := by
        have hv : (Nat.bit a.bodd a.div2).bits = a.bodd :: a.div2.bits := by
          apply Nat.bits_append_bit
          intro hdiv
          cases hbit : a.bodd
          · exact False.elim (hz (by rw [hdiv, hbit] at he; exact he))
          · rfl
        rw [← he] at hv
        exact hv
      rw [hc, bitPrefix, weightedBits, weightedBits, ih (j+1) _ ha']

/-- The polynomial 1+2^P+...+2^((m-1)*P), recursively exposing its digits. -/
def periodicMask (P : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => 1 + 2^P * periodicMask P m

theorem periodicMask_pos (P m : ℕ) : 0 < periodicMask P (m+1) := by
  simp only [periodicMask]
  omega

theorem periodicMask_sum (P m : ℕ) : periodicMask P m =
    ∑ j ∈ Finset.range m, 2^(j*P) := by
  induction m with
  | zero => simp [periodicMask]
  | succ m ih =>
    rw [periodicMask, ih, Finset.sum_range_succ', Finset.mul_sum]
    simp only [zero_mul, pow_zero, Nat.succ_mul, pow_add]
    ac_rfl

theorem periodic_mask_weight (w : ℕ → ℤ) (P : ℕ) (hP : 0 < P)
    (hw : ∀ i : ℕ, w (i+P) = w i) (m k : ℕ) :
    weightedBits w k (periodicMask P m).bits = (m:ℤ)*w k := by
  induction m generalizing k with
  | zero => simp [periodicMask, weightedBits]
  | succ m ih =>
    by_cases hm : m=0
    · subst m
      simp [periodicMask, weightedBits]
    · have hp : 1 < 2^P := Nat.one_lt_two_pow (by omega)
      have hd : 0 < periodicMask P m := by
        obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
        exact periodicMask_pos P n
      have hbits := bits_join P 1 (periodicMask P m) hp hd
      rw [periodicMask, Nat.add_comm, hbits, weightedBits_append, bitPrefix_length,
        weightedBits_prefix w k P 1 hp, Nat.one_bits, weightedBits, weightedBits,
        ih (k+P), hw]
      simp only [if_true, add_zero]
      push_cast
      ring

/-- The exact low/high digit calculation for the paper's periodic-ray witness. -/
theorem periodic_ray_weight (w : ℕ → ℤ) (P m : ℕ) (hP : 0 < P) (hm : 0 < m)
    (hw : ∀ i : ℕ, w (i+P) = w i) (k a : ℕ) (ha : a < 2^k) :
    weightedBits w 0 (a+2^k*periodicMask P m).bits =
      weightedBits w 0 a.bits + (m:ℤ)*w k := by
  have hpos : 0 < periodicMask P m := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    exact periodicMask_pos P n
  rw [Nat.add_comm, bits_join k a (periodicMask P m) ha hpos, weightedBits_append,
    bitPrefix_length, weightedBits_prefix w 0 k a ha, zero_add, periodic_mask_weight w P hP hw]

/-- TeX prop:examples(a), with arbitrary integer periodic weights. -/
theorem periodic_weight_colour_obstruction {α : Type*} (c : ℤ → α) (v : α)
    (w : ℕ → ℤ) {P m : ℕ} (hP : 0 < P) (hm : 0 < m)
    (hw : ∀ i : ℕ, w (i+P) = w i)
    (hc : ∀ n n' : ℤ, 0 < n → 0 < n' →
      weightedBits w 0 n.toNat.bits % (m:ℤ) = weightedBits w 0 n'.toNat.bits % (m:ℤ) →
      c n = c n') :
    ¬ ThreePermutable {n : ℤ | 0 < n ∧ c n = v} := by
  intro hS
  let S := {n : ℤ | 0 < n ∧ c n = v}
  obtain ⟨a,ha⟩ := hS.1.nonempty
  have ha0 : 0 < a := ha.1
  let d : ℕ := periodicMask P m
  have hd : 0 < d := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    exact periodicMask_pos P n
  obtain ⟨k,hk,hnot⟩ := dyadic_ray_piercing hS ha (d:=(d:ℤ)) (by omega) (a.toNat+1)
  have hka : a.toNat < 2^k := by have := Nat.lt_two_pow_self (n:=k); omega
  have hv : a+(2:ℤ)^k*(d:ℤ) = ((a.toNat+2^k*d : ℕ) : ℤ) := by
    push_cast
    rw [Int.toNat_of_nonneg ha0.le]
  have hnpos : 0 < a+(2:ℤ)^k*(d:ℤ) := by positivity
  apply hnot
  refine ⟨hnpos, (hc _ a hnpos ha0 ?_).trans ha.2⟩
  rw [hv, Int.toNat_natCast, periodic_ray_weight w P m hP hm hw k a.toNat hka,
    Int.add_mul_emod_self_left]

/-- The specific constant-weight two-colour case in prop:examples(a). -/
theorem thue_morse_colour_obstruction (v : ℤ) :
    ¬ ThreePermutable {n : ℤ | 0 < n ∧ weightedBits (fun _ => 1) 0 n.toNat.bits % 2 = v} :=
  periodic_weight_colour_obstruction (fun n => weightedBits (fun _ => 1) 0 n.toNat.bits % 2)
    v (fun _ => 1) (P:=1) (m:=2) (by omega) (by omega) (fun _ => rfl) (fun _ _ _ _ h => h)

private theorem pow2_lower {n k : ℕ} (h : n ≤ k) : (2:ℕ)^n ≤ 2^k :=
  Nat.pow_le_pow_right (by decide) h

theorem even_zero_witness_counts (k : ℕ) :
    binaryZeroCount (2^(2*k+3)+2) = 2*k+2 ∧
      binaryZeroCount (2^(2*k+4)+3) = 2*k+2 := by
  have hu := binaryZeroCount_high_bit (k:=2*k+3) (a:=2) (by
    have h := pow2_lower (n:=3) (k:=2*k+3) (by omega)
    omega)
  have hv := binaryZeroCount_high_bit (k:=2*k+4) (a:=3) (by
    have h := pow2_lower (n:=4) (k:=2*k+4) (by omega)
    omega)
  have hu' : (Nat.bits 2).count true = 1 := by decide
  have hv' : (Nat.bits 3).count true = 2 := by decide
  rw [hu'] at hu
  rw [hv'] at hv
  exact ⟨by omega,by omega⟩

theorem odd_zero_witness_counts (k : ℕ) :
    binaryZeroCount (2^(2*k+5)+5) = 2*k+3 ∧
      binaryZeroCount (2^(2*k+6)+8) = 2*k+5 := by
  have hu := binaryZeroCount_high_bit (k:=2*k+5) (a:=5) (by
    have h := pow2_lower (n:=5) (k:=2*k+5) (by omega)
    omega)
  have hv := binaryZeroCount_high_bit (k:=2*k+6) (a:=8) (by
    have h := pow2_lower (n:=6) (k:=2*k+6) (by omega)
    omega)
  have hu' : (Nat.bits 5).count true = 2 := by decide
  have hv' : (Nat.bits 8).count true = 1 := by decide
  rw [hu'] at hu
  rw [hv'] at hv
  exact ⟨by omega,by omega⟩

/-- The interleaving argument with the two actual paper anchors and their arithmetic. -/
theorem alternating_orbit_contradiction {S : Set ℤ} (hS : ThreePermutable S)
    {a b : ℤ} (ha : a ∈ S) (hb : b ∈ S) (u v : ℕ → ℤ)
    (hu : ∀ k, u k ∈ S) (hv : ∀ k, v k ∈ S)
    (huv : ∀ k, u k < v k) (hvu : ∀ k, v k < u (k+1))
    (hstep₁ : ∀ k, v k = 2*u k-a) (hstep₂ : ∀ k, u (k+1) = 2*v k-b) : False := by
  let s (n : ℕ) := if n%2=0 then u (n/2) else v (n/2)
  let f (n : ℕ) := if n%2=0 then a else b
  have hh₁ (n : ℕ) (hn : n%2=0) : s n = u (n/2) ∧ s (n+1) = v (n/2) := by
    have hp : (n+1)%2 ≠ 0 := by omega
    have he : (n+1)/2 = n/2 := by omega
    simp only [s,hn,hp,if_true,if_false,he,and_self]
  have hh₂ (n : ℕ) (hn : n%2≠0) : s n = v (n/2) ∧ s (n+1) = u (n/2+1) := by
    have hp : (n+1)%2 = 0 := by omega
    have he : (n+1)/2 = n/2+1 := by omega
    simp only [s,hn,hp,if_true,if_false,he,and_self]
  apply no_finite_anchor_orbit hS (F:={a,b}) (Set.finite_singleton b |>.insert a)
    (by
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact ha
      · exact hb) s f
  · apply strictMono_nat_of_lt_succ
    intro n
    by_cases hn : n%2=0
    · rw [(hh₁ n hn).1,(hh₁ n hn).2]; exact huv _
    · rw [(hh₂ n hn).1,(hh₂ n hn).2]; exact hvu _
  · intro n
    by_cases hn : n%2=0
    · rw [(hh₁ n hn).1]; exact hu _
    · rw [(hh₂ n hn).1]; exact hv _
  · intro n
    by_cases hn : n%2=0 <;> simp [f,hn]
  · intro n
    by_cases hn : n%2=0
    · rw [(hh₁ n hn).1,(hh₁ n hn).2]; simpa only [f,hn,if_true] using hstep₁ (n/2)
    · rw [(hh₂ n hn).1,(hh₂ n hn).2]; simpa only [f,hn,if_false] using hstep₂ (n/2)

/-- TeX prop:examples(b), using the two specified interleaved orbits and their anchors. -/
theorem zero_digit_parity_obstruction (r : ℕ) :
    ¬ ThreePermutable {n : ℤ | 0 < n ∧ binaryZeroCount n.toNat % 2 = r} := by
  intro hS
  let S := {n : ℤ | 0 < n ∧ binaryZeroCount n.toNat % 2 = r}
  obtain ⟨x,hx⟩ := hS.1.nonempty
  have hx' := hx.2
  have hcases : r=0 ∨ r=1 := by omega
  rcases hcases with hr | hr
  · rw [hr] at hS
    let u (k : ℕ) : ℤ := (2:ℤ)^(2*k+3)+2
    let v (k : ℕ) : ℤ := (2:ℤ)^(2*k+4)+3
    have h(a) : 0 < (2:ℤ)^a := by positivity
    apply alternating_orbit_contradiction hS (a:=1) (b:=4) (by decide) (by decide) u v
    · intro k
      have he : u k = ((2^(2*k+3)+2 : ℕ):ℤ) := by push_cast; rfl
      have hcnt := (even_zero_witness_counts k).1
      change 0 < u k ∧ binaryZeroCount (u k).toNat%2 = 0
      rw [he,Int.toNat_natCast,hcnt]
      exact ⟨by positivity, by omega⟩
    · intro k
      have he : v k = ((2^(2*k+4)+3 : ℕ):ℤ) := by push_cast; rfl
      have hcnt := (even_zero_witness_counts k).2
      change 0 < v k ∧ binaryZeroCount (v k).toNat%2 = 0
      rw [he,Int.toNat_natCast,hcnt]
      exact ⟨by positivity, by omega⟩
    · intro k
      have he : 2*k+4 = 2*k+3+1 := by omega
      dsimp [u,v]
      rw [he, pow_succ (2:ℤ) (2*k+3)]
      have hp := h (2*k+3)
      nlinarith only [hp]
    · intro k
      have he : 2*(k+1)+3 = 2*k+4+1 := by omega
      dsimp [u,v]
      rw [he, pow_succ (2:ℤ) (2*k+4)]
      have hp₂ : (2:ℤ) ≤ 2^(2*k+4) := by
        have hnat := pow2_lower (n:=1) (k:=2*k+4) (by omega)
        exact_mod_cast hnat
      nlinarith only [hp₂]
    · intro k
      have he : 2*k+4 = 2*k+3+1 := by omega
      dsimp [u,v]
      rw [he,pow_succ]
      ring
    · intro k
      have he : 2*(k+1)+3 = 2*k+4+1 := by omega
      dsimp [u,v]
      rw [he,pow_succ]
      ring
  · rw [hr] at hS
    let u (k : ℕ) : ℤ := (2:ℤ)^(2*k+5)+5
    let v (k : ℕ) : ℤ := (2:ℤ)^(2*k+6)+8
    have h(a) : 0 < (2:ℤ)^a := by positivity
    apply alternating_orbit_contradiction hS (a:=2) (b:=11) (by decide) (by decide) u v
    · intro k
      have he : u k = ((2^(2*k+5)+5 : ℕ):ℤ) := by push_cast; rfl
      have hcnt := (odd_zero_witness_counts k).1
      change 0 < u k ∧ binaryZeroCount (u k).toNat%2 = 1
      rw [he,Int.toNat_natCast,hcnt]
      exact ⟨by positivity, by omega⟩
    · intro k
      have he : v k = ((2^(2*k+6)+8 : ℕ):ℤ) := by push_cast; rfl
      have hcnt := (odd_zero_witness_counts k).2
      change 0 < v k ∧ binaryZeroCount (v k).toNat%2 = 1
      rw [he,Int.toNat_natCast,hcnt]
      exact ⟨by positivity, by omega⟩
    · intro k
      have he : 2*k+6 = 2*k+5+1 := by omega
      dsimp [u,v]
      rw [he, pow_succ (2:ℤ) (2*k+5)]
      have hp := h (2*k+5)
      nlinarith only [hp]
    · intro k
      have he : 2*(k+1)+5 = 2*k+6+1 := by omega
      dsimp [u,v]
      rw [he, pow_succ (2:ℤ) (2*k+6)]
      have hp₂ : (4:ℤ) ≤ 2^(2*k+6) := by
        have hnat := pow2_lower (n:=2) (k:=2*k+6) (by omega)
        exact_mod_cast hnat
      nlinarith only [hp₂]
    · intro k
      have he : 2*k+6 = 2*k+5+1 := by omega
      dsimp [u,v]
      rw [he,pow_succ]
      ring
    · intro k
      have he : 2*(k+1)+5 = 2*k+6+1 := by omega
      dsimp [u,v]
      rw [he,pow_succ]
      ring

end ResidueDeficits

#print axioms ResidueDeficits.periodic_weight_colour_obstruction
#print axioms ResidueDeficits.thue_morse_colour_obstruction
#print axioms ResidueDeficits.zero_digit_parity_obstruction
