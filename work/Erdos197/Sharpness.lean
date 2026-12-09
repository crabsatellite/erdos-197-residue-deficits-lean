import Erdos197.Main
import Mathlib.Algebra.BigOperators.Ring.Finset
open scoped BigOperators
namespace ResidueDeficits

/-- A finite reverse-binary rank: the lowest original bit has the highest priority. -/
def reverseRank : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => (n%2)*2^k + reverseRank k (n/2)

theorem reverseRank_lt (k n : ℕ) : reverseRank k n < 2^k := by
  induction k generalizing n with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    have hh := ih (n/2)
    rw [reverseRank,pow_succ]
    have h : n%2 = 0 ∨ n%2 = 1 := by omega
    rcases h with h | h <;> rw [h] <;> simp <;> omega

theorem reverseRank_inj (k : ℕ) {a b : ℕ} (ha : a < 2^k) (hb : b < 2^k) :
    reverseRank k a = reverseRank k b → a = b := by
  induction k generalizing a b with
  | zero => intro _; omega
  | succ k ih =>
    intro he
    have ha' : a/2 < 2^k := by rw [pow_succ] at ha; omega
    have hb' : b/2 < 2^k := by rw [pow_succ] at hb; omega
    have hal := reverseRank_lt k (a/2)
    have hbl := reverseRank_lt k (b/2)
    rw [reverseRank,reverseRank] at he
    have hpar : a%2 = b%2 := by
      have h₁ : a%2 = 0 ∨ a%2 = 1 := by omega
      have h₂ : b%2 = 0 ∨ b%2 = 1 := by omega
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rw [h₁,h₂] at he ⊢ <;>
        simp at he ⊢ <;> omega
    rw [hpar] at he
    have hsub := ih ha' hb' (by omega)
    omega

/-- The reverse-binary order is progression-free on any finite rank window. -/
theorem reverseRank_apfree (k : ℕ) {a b c : ℕ} (hc : c < 2^k)
    (hab : a < b) (hbc : b < c) (hap : a+c=2*b) :
    (reverseRank k b < reverseRank k a ∧ reverseRank k b < reverseRank k c) ∨
    (reverseRank k a < reverseRank k b ∧ reverseRank k c < reverseRank k b) := by
  induction k generalizing a b c with
  | zero => omega
  | succ k ih =>
    have hac : a%2=c%2 := by omega
    by_cases hpar : a%2=b%2
    · have hsub := ih (a:=a/2) (b:=b/2) (c:=c/2) (by rw [pow_succ] at hc; omega)
        (by omega) (by omega) (by omega)
      rw [reverseRank,reverseRank,reverseRank,hpar,← hac,hpar]
      rcases hsub with h | h
      · exact Or.inl ⟨by omega,by omega⟩
      · exact Or.inr ⟨by omega,by omega⟩
    · have hal := reverseRank_lt k (a/2)
      have hbl := reverseRank_lt k (b/2)
      have hcl := reverseRank_lt k (c/2)
      have hh : (a%2=0 ∧ b%2=1) ∨ (a%2=1 ∧ b%2=0) := by omega
      rw [reverseRank,reverseRank,reverseRank,← hac]
      rcases hh with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · right; rw [ha,hb]; simp; omega
      · left; rw [ha,hb]; simp; omega

/-- Geneson (3.5), with initial endpoint M₀=1. -/
def stageMax : ℕ → ℕ
  | 0 => 1
  | k+1 => 8 * stageMax k * 4^(k+1)

/-- L_{k+1} in the paper. Blocks below are indexed k=0,1,... for B_{k+1}. -/
def stageScale (k : ℕ) : ℕ := 4 * stageMax k

def octaveScale (k j : ℕ) : ℕ := stageScale k * 4^j

def stageBlock (k : ℕ) : Set ℤ :=
  {n | ∃ j : ℕ, j ≤ k+1 ∧ n ∈ Set.Icc ((octaveScale k j : ℤ)+stageMax k) (2*(octaveScale k j : ℤ))}

/-- The exact one-sided Geneson witness G from the sharpness section. -/
def genesonSet : Set ℤ := ⋃ k : ℕ, stageBlock k

theorem stageMax_pos (k : ℕ) : 0 < stageMax k := by
  induction k with
  | zero => decide
  | succ k ih =>
    change 0 < 8 * stageMax k * 4^(k+1)
    positivity

theorem stageMax_strictMono : StrictMono stageMax := by
  apply strictMono_nat_of_lt_succ
  intro k
  have h := stageMax_pos k
  have hpow : 0 < (4:ℕ)^(k+1) := by positivity
  change stageMax k < 8*stageMax k*4^(k+1)
  nlinarith only [h, mul_le_mul_of_nonneg_left (show 1 ≤ (4:ℕ)^(k+1) by omega)
    (show 0 ≤ 8*stageMax k by omega)]

theorem octaveScale_pos (k j : ℕ) : 0 < octaveScale k j := by
  have h := stageMax_pos k
  unfold octaveScale stageScale
  positivity

theorem stageScale_le_octave (k j : ℕ) : stageScale k ≤ octaveScale k j := by
  have h : 1 ≤ (4:ℕ)^j := Nat.one_le_pow j 4 (by decide)
  simpa only [mul_one] using Nat.mul_le_mul_left (stageScale k) h

theorem octaveScale_succ (k j : ℕ) : octaveScale k (j+1) = 4*octaveScale k j := by
  unfold octaveScale
  rw [pow_succ]
  ring

theorem octaveScale_mono (k : ℕ) : Monotone (octaveScale k) := by
  intro i j h
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)

theorem stageMax_eq_top (k : ℕ) : stageMax (k+1) = 2*octaveScale k (k+1) := by
  change 8 * stageMax k * 4^(k+1) = 2*(4*stageMax k*4^(k+1))
  ring

theorem stageBlock_bounds {k : ℕ} {n : ℤ} (hn : n ∈ stageBlock k) :
    5*(stageMax k : ℤ) ≤ n ∧ n ≤ (stageMax (k+1) : ℤ) := by
  obtain ⟨j,hj,hlo,hhi⟩ := hn
  have h1 : (stageScale k : ℤ) ≤ (octaveScale k j : ℤ) := by exact_mod_cast stageScale_le_octave k j
  change ((4*stageMax k : ℕ):ℤ) ≤ _ at h1
  push_cast at h1
  have h2 : (octaveScale k j : ℤ) ≤ (octaveScale k (k+1) : ℤ) := by exact_mod_cast octaveScale_mono k hj
  have h3 : (stageMax (k+1) : ℤ) = 2*(octaveScale k (k+1) : ℤ) := by exact_mod_cast stageMax_eq_top k
  exact ⟨by omega, by omega⟩

theorem stageBlock_pos {k : ℕ} {n : ℤ} (hn : n ∈ stageBlock k) : 0 < n := by
  have h := stageBlock_bounds hn
  have h₀ := stageMax_pos k
  omega

theorem stageBlock_ordered {i k : ℕ} (hik : i < k) {a b : ℤ}
    (ha : a ∈ stageBlock i) (hb : b ∈ stageBlock k) : a < b := by
  have hM : (stageMax (i+1) : ℤ) ≤ stageMax k := by
    exact_mod_cast stageMax_strictMono.monotone (Nat.succ_le_iff.mpr hik)
  have hu := (stageBlock_bounds ha).2
  have hl := (stageBlock_bounds hb).1
  have h₀ := stageMax_pos k
  omega

theorem stageBlock_unique {i k : ℕ} {a : ℤ} (hi : a ∈ stageBlock i) (hk : a ∈ stageBlock k) :
    i = k := by
  rcases lt_trichotomy i k with h | h | h
  · exact False.elim (lt_irrefl _ (stageBlock_ordered h hi hk))
  · exact h
  · exact False.elim (lt_irrefl _ (stageBlock_ordered h hk hi))

theorem stage_early_limit {i k : ℕ} (hi : i < k) {a : ℤ} (ha : a ∈ stageBlock i) :
    a ≤ stageMax k :=
  (stageBlock_bounds ha).2.trans (by exact_mod_cast stageMax_strictMono.monotone (Nat.succ_le_iff.mpr hi))

/-- The original gap estimate when just one old point is in the progression. -/
theorem no_progression_one_old {k : ℕ} {a y z : ℤ} (ha : 1 ≤ a)
    (haM : a ≤ stageMax k) (hy : y ∈ stageBlock k) (hz : z ∈ stageBlock k)
    (hap : a+z = 2*y) : False := by
  obtain ⟨i,hi,hyi,hyj⟩ := hy
  obtain ⟨j,hj,hzj,hzk⟩ := hz
  by_cases h : j ≤ i
  · have hmono : (octaveScale k j : ℤ) ≤ octaveScale k i := by exact_mod_cast octaveScale_mono k h
    have hM := stageMax_pos k
    omega
  · have hji : i+1 ≤ j := by omega
    have hmono : (octaveScale k (i+1) : ℤ) ≤ octaveScale k j := by exact_mod_cast octaveScale_mono k hji
    rw [octaveScale_succ] at hmono
    push_cast at hmono
    omega

/-- The original gap estimate when two old points are in the progression. -/
theorem no_progression_two_old {k : ℕ} {a y z : ℤ} (ha : 1 ≤ a)
    (hy : y ≤ stageMax k) (hz : z ∈ stageBlock k) (hap : a+z=2*y) : False := by
  have h := (stageBlock_bounds hz).1
  have hM := stageMax_pos k
  omega

/-- Ordinal of the stage containing a point (only used on G). -/
noncomputable def stageOf (n : ℤ) : ℕ := by
  classical
  exact if h : ∃ k, n ∈ stageBlock k then h.choose else 0

theorem stageOf_eq {n : ℤ} {k : ℕ} (hn : n ∈ stageBlock k) : stageOf n = k := by
  unfold stageOf
  rw [dif_pos (show ∃ j, n ∈ stageBlock j from ⟨k,hn⟩)]
  exact stageBlock_unique (Exists.choose_spec (show ∃ j, n ∈ stageBlock j from ⟨k,hn⟩)) hn

/-- Stage-first position map: later stages start above every rank available earlier. -/
noncomputable def stagePosition (n : ℤ) : ℕ :=
  let k := stageOf n
  (∑ i ∈ Finset.range k, 2^(stageMax (i+1)+1)) +
    reverseRank (stageMax (k+1)+1) n.toNat

theorem stagePosition_eq {n : ℤ} {k : ℕ} (hn : n ∈ stageBlock k) :
    stagePosition n = (∑ i ∈ Finset.range k, 2^(stageMax (i+1)+1)) +
      reverseRank (stageMax (k+1)+1) n.toNat := by simp only [stagePosition,stageOf_eq hn]

theorem stage_rank_bound {k : ℕ} {n : ℤ} (hn : n ∈ stageBlock k) :
    n.toNat < 2^(stageMax (k+1)+1) := by
  have hn' : n.toNat ≤ stageMax (k+1) := by
    have := (stageBlock_bounds hn).2
    omega
  exact hn'.trans_lt ((Nat.lt_two_pow_self (n:=stageMax (k+1))).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))

theorem stage_position_ordered {i j : ℕ} {a b : ℤ} (hij : i < j)
    (ha : a ∈ stageBlock i) (hb : b ∈ stageBlock j) :
    stagePosition a < stagePosition b := by
  have hm : Monotone (fun k : ℕ => ∑ s ∈ Finset.range k, (2:ℕ)^(stageMax (s+1)+1)) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [Finset.sum_range_succ]
    exact Nat.le_add_right _ _
  have h := hm (show i+1 ≤ j by omega)
  change (∑ s ∈ Finset.range (i+1), (2:ℕ)^(stageMax (s+1)+1)) ≤
    ∑ s ∈ Finset.range j, (2:ℕ)^(stageMax (s+1)+1) at h
  rw [Finset.sum_range_succ] at h
  rw [stagePosition_eq ha, stagePosition_eq hb]
  have hRank := reverseRank_lt (stageMax (i+1)+1) a.toNat
  omega

theorem stage_no_cross_progression {a b c : ℤ} {i j k : ℕ}
    (ha : a ∈ stageBlock i) (hb : b ∈ stageBlock j) (hc : c ∈ stageBlock k)
    (hab : a < b) (hbc : b < c) (hap : a+c=2*b) : i=k ∧ j=k := by
  have hij : i ≤ j := by
    by_contra! h
    exact lt_asymm hab (stageBlock_ordered h hb ha)
  have hjk : j ≤ k := by
    by_contra! h
    exact lt_asymm hbc (stageBlock_ordered h hc hb)
  by_cases hj : j=k
  · subst j
    by_contra! he
    exact no_progression_one_old (by have := stageBlock_pos ha; omega)
      (stage_early_limit (by omega) ha) hb hc hap
  · have h : j < k := lt_of_le_of_ne hjk hj
    exact False.elim (no_progression_two_old (by have := stageBlock_pos ha; omega)
      (stage_early_limit h hb) hc hap)

/-- Geneson Lemma 3.3: concatenate reverse-binary finite stage orders, no mixed-stage AP. -/
theorem geneson_threePermutable : ThreePermutable genesonSet := by
  have hblock (n : ℤ) (hn : n ∈ genesonSet) : ∃ k, n ∈ stageBlock k := Set.mem_iUnion.mp hn
  have hleft (k : ℕ) : (5*(stageMax k : ℤ)) ∈ stageBlock k := by
    refine ⟨0, by omega, ?_⟩
    change (octaveScale k 0 : ℤ) + stageMax k ≤ 5*stageMax k ∧
      5*(stageMax k : ℤ) ≤ 2*(octaveScale k 0 : ℤ)
    simp only [octaveScale, pow_zero, mul_one, stageScale]
    push_cast
    have h := stageMax_pos k
    omega
  have hinf : genesonSet.Infinite := by
    apply Set.infinite_of_injective_forall_mem (f:=fun k : ℕ => 5*(stageMax k : ℤ))
    · intro i j he
      apply stageMax_strictMono.injective
      change 5*(stageMax i : ℤ) = 5*(stageMax j : ℤ) at he
      omega
    · exact fun k => Set.mem_iUnion.mpr ⟨k,hleft k⟩
  refine ⟨hinf, ?_, stagePosition, ?_, ?_⟩
  · intro n hn
    obtain ⟨k,hk⟩ := hblock n hn
    exact stageBlock_pos hk
  · intro a ha b hb he
    obtain ⟨i,hi⟩ := hblock a ha
    obtain ⟨j,hj⟩ := hblock b hb
    rcases lt_trichotomy i j with h | rfl | h
    · exact False.elim (ne_of_lt (stage_position_ordered h hi hj) he)
    · rw [stagePosition_eq hi,stagePosition_eq hj] at he
      have hh := reverseRank_inj (stageMax (i+1)+1) (stage_rank_bound hi)
        (stage_rank_bound hj) (by omega : reverseRank _ a.toNat = reverseRank _ b.toNat)
      have h₁ := stageBlock_pos hi
      have h₂ := stageBlock_pos hj
      omega
    · exact False.elim (ne_of_lt (stage_position_ordered h hj hi) he.symm)
  · intro a b c ha hb hc hab hbc hap
    obtain ⟨i,hi⟩ := hblock a ha
    obtain ⟨j,hj⟩ := hblock b hb
    obtain ⟨k,hk⟩ := hblock c hc
    obtain ⟨hei,hej⟩ := stage_no_cross_progression hi hj hk hab hbc hap
    subst i
    subst j
    have h₁ := stageBlock_pos hi
    have h₂ := stageBlock_pos hj
    have h₃ := stageBlock_pos hk
    have hh := reverseRank_apfree (stageMax (k+1)+1) (a:=a.toNat) (b:=b.toNat)
      (stage_rank_bound hk) (by omega) (by omega) (by omega)
    rw [stagePosition_eq hi,stagePosition_eq hj,stagePosition_eq hk]
    rcases hh with hh | hh
    · exact Or.inl ⟨by omega,by omega⟩
    · exact Or.inr ⟨by omega,by omega⟩

/-- Paper scale T=L_k 4^j + M_{k-1}; k=0 represents paper's k=1. -/
def sharpT (k j : ℕ) : ℤ := (octaveScale k j : ℤ) + stageMax k

theorem geneson_window {k j : ℕ} (hj : j ≤ k+1) {n : ℤ}
    (hlo : sharpT k j ≤ n) (hhi : n ≤ 2*sharpT k j) :
    n ∈ genesonSet ↔ n ≤ 2*(octaveScale k j : ℤ) := by
  have hA : (4:ℤ)*(stageMax k : ℤ) ≤ octaveScale k j := by
    exact_mod_cast stageScale_le_octave k j
  have hM := stageMax_pos k
  have hU : (2:ℤ)*(octaveScale k j : ℤ) ≤ stageMax (k+1) := by
    have he : (stageMax (k+1) : ℤ) = 2*(octaveScale k (k+1) : ℤ) := by
      exact_mod_cast stageMax_eq_top k
    rw [he]
    have hm : (octaveScale k j : ℤ) ≤ octaveScale k (k+1) := by
      exact_mod_cast octaveScale_mono k hj
    omega
  constructor
  · intro hn
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hn
    rcases lt_trichotomy i k with hic | rfl | hic
    · have hm := stage_early_limit hic hi
      unfold sharpT at hlo
      omega
    · obtain ⟨l,hl,hL,hR⟩ := hi
      by_cases hl' : l ≤ j
      · have hm : (octaveScale i l : ℤ) ≤ octaveScale i j := by exact_mod_cast octaveScale_mono i hl'
        omega
      · have hm : (octaveScale i (j+1) : ℤ) ≤ octaveScale i l := by
          exact_mod_cast octaveScale_mono i (show j+1 ≤ l by omega)
        rw [octaveScale_succ] at hm
        push_cast at hm
        unfold sharpT at hhi
        omega
    · have h₁ := (stageBlock_bounds hi).1
      have h₂ : (stageMax (k+1) : ℤ) ≤ stageMax i := by
        exact_mod_cast stageMax_strictMono.monotone (Nat.succ_le_iff.mpr hic)
      unfold sharpT at hhi
      omega
  · intro h
    exact Set.mem_iUnion.mpr ⟨k,j,hj,hlo,h⟩

/-- Exactly the omitted top interval, no off-by-one endpoints. -/
theorem geneson_missing_exact {k j : ℕ} (hj : j ≤ k+1) :
    missingPoints genesonSet 1 0 (sharpT k j) =
      Finset.Icc (2*(octaveScale k j : ℤ)+1) (2*sharpT k j) := by
  ext n
  rw [mem_missingPoints,Finset.mem_Icc]
  have hA : (4:ℤ)*(stageMax k : ℤ) ≤ octaveScale k j := by
    exact_mod_cast stageScale_le_octave k j
  have hM := stageMax_pos k
  constructor
  · rintro ⟨hlo,hhi,_,hnot⟩
    have he := geneson_window hj hlo hhi
    exact ⟨by have := mt he.mpr hnot; omega,hhi⟩
  · rintro ⟨hlo,hhi⟩
    have hT : sharpT k j ≤ n := by unfold sharpT; omega
    have he := geneson_window hj hT hhi
    exact ⟨hT,hhi,by simp,fun h => by have := he.mp h; omega⟩

/-- The precise D_{1,0}=2M_{k-1} displayed in the note. -/
theorem geneson_deficit_exact {k j : ℕ} (hj : j ≤ k+1) :
    deficit genesonSet 1 0 (sharpT k j) = 2*stageMax k := by
  unfold deficit
  rw [geneson_missing_exact hj,Int.card_Icc]
  unfold sharpT
  omega

theorem geneson_terminal_interval (k : ℕ) :
    Set.Icc (sharpT k (k+1)) (2*sharpT k (k+1)-2*stageMax k) ⊆ genesonSet := by
  intro n hn
  have h₁ : sharpT k (k+1) ≤ n := hn.1
  have h₂ : n ≤ 2*sharpT k (k+1)-2*stageMax k := hn.2
  have hM := stageMax_pos k
  apply (geneson_window (Nat.le_refl _) h₁ (by omega)).mpr
  unfold sharpT at h₂
  omega

theorem deficit_le_full (S : Set ℤ) (q r T : ℤ) : deficit S q r T ≤ deficit S 1 0 T := by
  apply Finset.card_le_card
  intro n hn
  obtain ⟨h₁,h₂,_,h₄⟩ := mem_missingPoints.mp hn
  exact mem_missingPoints.mpr ⟨h₁,h₂,by simp,h₄⟩

/-- The manuscript's sharp upper bound in a division-free form valid at each terminal octave. -/
theorem geneson_terminal_ratio_bound (q r : ℤ) (k : ℕ) :
    (deficit genesonSet q r (sharpT k (k+1)) : ℤ) * (2*4^(k+1)) ≤ sharpT k (k+1) := by
  have h := deficit_le_full genesonSet q r (sharpT k (k+1))
  rw [geneson_deficit_exact (Nat.le_refl _)] at h
  have hh : (deficit genesonSet q r (sharpT k (k+1)) : ℤ) ≤ 2*stageMax k := by
    exact_mod_cast h
  have he := mul_le_mul_of_nonneg_right hh (show (0:ℤ) ≤ 2*4^(k+1) by positivity)
  refine he.trans ?_
  unfold sharpT octaveScale stageScale
  push_cast
  have hM : 0 ≤ (stageMax k : ℤ) := by positivity
  nlinarith only [hM]

theorem stageMax_ge_index (k : ℕ) : k+1 ≤ stageMax k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h : stageMax k < stageMax (k+1) := stageMax_strictMono (Nat.lt_succ_self k)
    omega

theorem geneson_terminal_scale_ge_index (k : ℕ) : (k:ℤ)+1 ≤ sharpT k (k+1) := by
  have h : (k:ℤ)+1 ≤ stageMax k := by exact_mod_cast stageMax_ge_index k
  unfold sharpT
  omega

/-- Along the actual terminal scales the full deficit diverges, while the relative count vanishes. -/
theorem geneson_terminal_deficit_diverges (K : ℕ) :
    ∀ k : ℕ, K ≤ k → K < deficit genesonSet 1 0 (sharpT k (k+1)) := by
  intro k hk
  rw [geneson_deficit_exact (Nat.le_refl _)]
  have h := stageMax_ge_index k
  omega

/-- Arbitrarily small prescribed positive rational proportion, with a proof over integers. -/
theorem geneson_terminal_ratio_tends_to_zero (q r : ℤ) (a b : ℕ) (ha : 0 < a) :
    ∀ k : ℕ, b ≤ k → (b:ℤ)*(deficit genesonSet q r (sharpT k (k+1)):ℤ) <
      (a:ℤ)*sharpT k (k+1) := by
  intro k hk
  let D := (deficit genesonSet q r (sharpT k (k+1)):ℤ)
  let T := sharpT k (k+1)
  have hT : 0 < T := by
    have h := geneson_terminal_scale_ge_index k
    change 0 < sharpT k (k+1)
    omega
  have hd : 0 ≤ D := by dsimp [D]; positivity
  have hden : (b:ℤ) < 2*4^(k+1) := by
    have hf : (2:ℕ)^(k+1) ≤ 4^(k+1) := Nat.pow_le_pow_left (by decide) _
    have hlt := Nat.lt_two_pow_self (n:=k+1)
    have hfin : b < 2*4^(k+1) := by omega
    exact_mod_cast hfin
  have hT' := geneson_terminal_ratio_bound q r k
  change D*(2*4^(k+1)) ≤ T at hT'
  have hA : T ≤ (a:ℤ)*T := by
    calc T = 1*T := (one_mul T).symm
      _ ≤ (a:ℤ)*T := mul_le_mul_of_nonneg_right (by omega) hT.le
  change (b:ℤ)*D < (a:ℤ)*T
  by_cases hD : D=0
  · rw [hD,mul_zero]
    exact hT.trans_le hA
  · have hprod := mul_lt_mul_of_pos_right hden (show 0 < D by omega)
    rw [mul_comm (2*4^(k+1)) D] at hprod
    exact (hprod.trans_le hT').trans_le hA

/-- In particular no eventual positive rational linear lower bound is possible. -/
theorem no_universal_linear_deficit_bound (q r : ℤ) (a b : ℕ) (ha : 0 < a) :
    ¬ (∃ X : ℤ, ∀ T : ℤ, X ≤ T → (a:ℤ)*T ≤ (b:ℤ)*deficit genesonSet q r T) := by
  rintro ⟨X,hX⟩
  let k := max b X.toNat
  have hge := geneson_terminal_scale_ge_index k
  have hX' : X ≤ sharpT k (k+1) := by
    have h₀ : X.toNat ≤ k := le_max_right _ _
    omega
  exact (not_lt_of_ge (hX _ hX')) (geneson_terminal_ratio_tends_to_zero q r a b ha k (le_max_left _ _))


end ResidueDeficits

#print axioms ResidueDeficits.geneson_threePermutable
#print axioms ResidueDeficits.geneson_window
#print axioms ResidueDeficits.geneson_deficit_exact
#print axioms ResidueDeficits.geneson_terminal_interval
#print axioms ResidueDeficits.geneson_terminal_ratio_bound
#print axioms ResidueDeficits.geneson_terminal_deficit_diverges
#print axioms ResidueDeficits.geneson_terminal_ratio_tends_to_zero
#print axioms ResidueDeficits.no_universal_linear_deficit_bound
