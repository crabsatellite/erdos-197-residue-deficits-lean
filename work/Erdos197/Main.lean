import Erdos197.Interval

namespace ResidueDeficits

/-- The set of missing points counted by the paper, with both endpoints included. -/
noncomputable def missingPoints (S : Set ℤ) (q r T : ℤ) : Finset ℤ := by
  classical
  exact (Finset.Icc T (2*T)).filter (fun n => (n-r)%q = 0 ∧ n ∉ S)

noncomputable def deficit (S : Set ℤ) (q r T : ℤ) : ℕ := (missingPoints S q r T).card

theorem mem_missingPoints {S : Set ℤ} {q r T n : ℤ} :
    n ∈ missingPoints S q r T ↔ T ≤ n ∧ n ≤ 2*T ∧ (n-r)%q = 0 ∧ n ∉ S := by
  classical
  simp only [missingPoints, Finset.mem_filter, Finset.mem_Icc]
  tauto

/-- The index of the subclass reached by a given parent-class element. -/
def subclassIndex (K : ℕ) (q r n : ℤ) : Fin (K+1) :=
  ⟨(((n-r)/q) % ((K:ℤ)+1)).toNat, by
    have hp : (0 : ℤ) < (K:ℤ)+1 := by omega
    have hl := Int.emod_nonneg ((n-r)/q) hp.ne'
    have hr := Int.emod_lt_of_pos ((n-r)/q) hp
    omega⟩

/-- Convert the paper's subclass residue to the index of its disjoint class. -/
theorem subclass_index_eq {K : ℕ} {q r n : ℤ} (hq : 0 < q) (i : Fin (K+1))
    (hm : (n-(r+(i.val:ℤ)*q)) % (((K:ℤ)+1)*q) = 0) :
    subclassIndex K q r n = i ∧ (n-r)%q = 0 := by
  let d := (K:ℤ)+1
  let k := (n-(r+(i.val:ℤ)*q)) / (d*q)
  have he := Int.emod_add_mul_ediv (n-(r+(i.val:ℤ)*q)) (d*q)
  change (n-(r+(i.val:ℤ)*q)) % (d*q) = 0 at hm
  rw [hm, zero_add] at he
  change d*q*k = n-(r+(i.val:ℤ)*q) at he
  have hp : n-r = q*((i.val:ℤ)+d*k) := by
    calc
      n-r = d*q*k+(i.val:ℤ)*q := by omega
      _ = q*((i.val:ℤ)+d*k) := by ring
  have hd : 0 < d := by dsimp [d]; omega
  have hiv : (i.val:ℤ) < d := by have := i.isLt; dsimp [d]; omega
  constructor
  · apply Fin.ext
    change (((n-r)/q) % d).toNat = i.val
    rw [hp, Int.mul_ediv_cancel_left _ hq.ne']
    have hrem : ((i.val:ℤ)+d*k)%d = (i.val:ℤ) := by
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) hiv]
    rw [hrem]
    simp
  · rw [hp, Int.mul_emod_right]

/-- K omissions cannot meet all K+1 subclasses. -/
theorem complete_subclass {S : Set ℤ} {q r T : ℤ} {K : ℕ}
    (hq : 0 < q) (hD : deficit S q r T ≤ K) :
    ∃ i : Fin (K+1), ∀ n : ℤ, T ≤ n → n ≤ 2*T →
      (n-(r+(i.val:ℤ)*q)) % (((K:ℤ)+1)*q) = 0 → n ∈ S := by
  classical
  let A := (missingPoints S q r T).image (subclassIndex K q r)
  have hCard : A.card ≤ K := Finset.card_image_le.trans hD
  have hlt : A.card < (Finset.univ : Finset (Fin (K+1))).card := by
    rw [Finset.card_fin]
    omega
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨i, fun n hn hn' hm => ?_⟩
  by_contra hno
  obtain ⟨hi',hrem⟩ := subclass_index_eq hq i hm
  exact hi (Finset.mem_image.mpr ⟨n, mem_missingPoints.mpr ⟨hn,hn',hrem,hno⟩, hi'⟩)

/-- A fixed index appears on a cofinal subset: finite union of bounded fibres is bounded. -/
theorem cofinal_fixed_index {K : ℕ} {P : Fin (K+1) → ℤ → Prop}
    (h : ∀ X : ℤ, ∃ T : ℤ, X < T ∧ ∃ i, P i T) :
    ∃ i, ∀ X : ℤ, ∃ T : ℤ, X < T ∧ P i T := by
  classical
  by_contra! hc
  choose X hX using hc
  let M := (Finset.univ : Finset (Fin (K+1))).sup' ⟨0, Finset.mem_univ _⟩ X
  obtain ⟨T, hT, i, hi⟩ := h M
  have hle : X i ≤ M := Finset.le_sup' X (Finset.mem_univ i)
  exact hX i T (hle.trans_lt hT) hi

/-- Normalization of the chosen residue representative, including negative original r. -/
theorem normalized_residue {Q s a : ℤ} (_hQ : 0 < Q) (ha : a = s % Q) (m : ℤ) :
    (Q*m+a-s)%Q = 0 := by
  have h := Int.emod_add_mul_ediv s Q
  have he : Q*m+a-s = Q*(m-s/Q) := by rw [mul_sub]; omega
  rw [he, Int.mul_emod_right]

/-- Pull-back block arithmetic, with the exact loss of two endpoints in the paper. -/
theorem rounded_pullback_bounds {Q a T : ℤ} (hQ : 0 < Q) (ha : 0 ≤ a) (hT : a < T) :
    let L := (T-a+Q-1)/Q
    1 ≤ L ∧ (∀ m : ℤ, L ≤ m → m ≤ 2*L-2 → T ≤ Q*m+a ∧ Q*m+a ≤ 2*T) := by
  let L := (T-a+Q-1)/Q
  have h := Int.emod_add_mul_ediv (T-a+Q-1) Q
  change (T-a+Q-1)%Q + Q*L = T-a+Q-1 at h
  have hlt := Int.emod_lt_of_pos (T-a+Q-1) hQ
  have hnn := Int.emod_nonneg (T-a+Q-1) hQ.ne'
  have hQL : 0 < Q*L := by omega
  have hL : 1 ≤ L := by
    by_contra! hL
    exact hQL.not_ge (mul_nonpos_of_nonneg_of_nonpos hQ.le (by omega))
  refine ⟨hL, ?_⟩
  intro m hl hu
  change L ≤ m at hl
  change m ≤ 2*L-2 at hu
  have hlo := mul_le_mul_of_nonneg_left hl hQ.le
  have hhi := mul_le_mul_of_nonneg_left hu hQ.le
  have he : Q*(2*L-2) = 2*(Q*L)-2*Q := by ring
  rw [he] at hhi
  omega

/-- Literal thm:main, expressed with the paper's eventual threshold quantifiers. -/
theorem residue_deficit_eventually_gt {S : Set ℤ} (hS : ThreePermutable S)
    (q r : ℤ) (hq : 1 ≤ q) (K : ℕ) :
    ∃ X : ℤ, ∀ T : ℤ, X ≤ T → K < deficit S q r T := by
  by_contra! hfail
  let Q := ((K:ℤ)+1)*q
  have hQ : 0 < Q := mul_pos (by omega) (by omega)
  let C (i : Fin (K+1)) (T : ℤ) :=
    ∀ n : ℤ, T ≤ n → n ≤ 2*T → (n-(r+(i.val:ℤ)*q))%Q = 0 → n ∈ S
  have hc : ∀ X : ℤ, ∃ T : ℤ, X < T ∧ ∃ i, C i T := by
    intro X
    obtain ⟨T, hT, hD⟩ := hfail (X+1)
    exact ⟨T, by omega, complete_subclass (by omega) hD⟩
  obtain ⟨i, hi⟩ := cofinal_fixed_index hc
  let a := (r+(i.val:ℤ)*q)%Q
  have ha : 0 ≤ a := Int.emod_nonneg _ hQ.ne'
  have _haQ : a < Q := Int.emod_lt_of_pos _ hQ
  let S' := {m : ℤ | 0 < m ∧ Q*m+a ∈ S}
  have hcof : ∀ X : ℤ, ∃ L : ℤ, max 2 X < L ∧ Set.Icc L (2*L-2) ⊆ S' := by
    intro X
    let Y := max 2 X
    obtain ⟨T, hT, hout⟩ := hi (a+Q*Y)
    have hTY : a < T := by
      have hY : 0 ≤ Y := by dsimp [Y]; omega
      have hm := mul_nonneg hQ.le hY
      omega
    let L := (T-a+Q-1)/Q
    have hround := rounded_pullback_bounds hQ ha hTY
    have hqL : T-a ≤ Q*L := by
      have h := Int.emod_add_mul_ediv (T-a+Q-1) Q
      have ht := Int.emod_lt_of_pos (T-a+Q-1) hQ
      change (T-a+Q-1)%Q + Q*L = T-a+Q-1 at h
      omega
    have hYL : Y < L := by
      by_contra! hn
      have hm := mul_le_mul_of_nonneg_left hn hQ.le
      omega
    refine ⟨L,hYL,?_⟩
    intro m hm
    have hml : L ≤ m := hm.1
    have hmr : m ≤ 2*L-2 := hm.2
    have hb := hround.2 m hml hmr
    have hrem : (Q*m+a-(r+(i.val:ℤ)*q))%Q = 0 := normalized_residue hQ rfl m
    exact ⟨by have hh := hround.1; change 1 ≤ L at hh; omega, hout _ hb.1 hb.2 hrem⟩
  have hSin : S'.Infinite := by
    intro hfin
    obtain ⟨X,hX⟩ := hfin.bddAbove
    obtain ⟨L,hL,hsub⟩ := hcof X
    have hm : L ∈ S' := hsub ⟨le_rfl,by omega⟩
    exact (not_le_of_gt (by omega : X < L)) (hX hm)
  have hS' : ThreePermutable S' :=
    affine_pullback hS (by omega) ha hSin (fun _ hx => hx.1) (fun _ hx => hx.2)
  obtain ⟨X,hX⟩ := (interval_obstruction hS' (K:=2) (by omega)).bddAbove
  obtain ⟨L,hL,hsub⟩ := hcof X
  have hXL : X < L := by omega
  exact (not_le_of_gt hXL) (hX ⟨by omega,hsub⟩)

end ResidueDeficits

#print axioms ResidueDeficits.residue_deficit_eventually_gt
