import Erdos197.Main

namespace ResidueDeficits

/-- Points of a second class in the closed doubling interval and designated residue. -/
noncomputable def classPoints (A : Set ℤ) (q r T : ℤ) : Finset ℤ := by
  classical
  exact (Finset.Icc T (2*T)).filter (fun n => (n-r)%q = 0 ∧ n ∈ A)

theorem classPoints_eq_missing_of_partition {A B : Set ℤ} (q r : ℤ) {T : ℤ}
    (hT : 1 ≤ T) (hAB : ∀ n : ℤ, 0 < n → (n ∈ A ↔ n ∉ B)) :
    classPoints A q r T = missingPoints B q r T := by
  classical
  ext n
  simp only [classPoints, Finset.mem_filter, Finset.mem_Icc, mem_missingPoints]
  by_cases hn : T ≤ n
  · have he := hAB n (by omega)
    tauto
  · tauto

/-- TeX cor:mixing, covering the positive indices of a genuine partition. -/
theorem partition_mixing {A B : Set ℤ} (hB : ThreePermutable B)
    (hAB : ∀ n : ℤ, 0 < n → (n ∈ A ↔ n ∉ B))
    (q r : ℤ) (hq : 1 ≤ q) (K : ℕ) :
    ∃ X : ℤ, ∀ T : ℤ, X ≤ T → K < (classPoints A q r T).card := by
  obtain ⟨X,hX⟩ := residue_deficit_eventually_gt hB q r hq K
  refine ⟨max 1 X, fun T hT => ?_⟩
  rw [classPoints_eq_missing_of_partition q r (by omega) hAB]
  exact hX T (by omega)

/-- Zero may be in either part: its deletion from an infinite set leaves an infinite enumeration. -/
def ThreePermutableNonnegative (S : Set ℤ) : Prop :=
  S.Infinite ∧ (∀ x ∈ S, 0 ≤ x) ∧ ∃ p : ℤ → ℕ, Set.InjOn p S ∧ APFree S p

theorem positive_restriction {B : Set ℤ} (hB : ThreePermutableNonnegative B) :
    ThreePermutable (B ∩ Set.Ioi 0) := by
  obtain ⟨hbin,hnon,p,hinj,hfree⟩ := hB
  have hi : (B \ {0}).Infinite := hbin.diff (Set.finite_singleton 0)
  have he : B \ {0} = B ∩ Set.Ioi 0 := by
    ext x
    change (x ∈ B ∧ x ≠ 0) ↔ (x ∈ B ∧ 0 < x)
    constructor
    · exact fun ⟨hx,he⟩ => ⟨hx, by have := hnon x hx; omega⟩
    · exact fun ⟨hx,hpos⟩ => ⟨hx,hpos.ne'⟩
  have hsub : B ∩ Set.Ioi 0 ⊆ B := fun _ hx => hx.1
  exact ⟨he ▸ hi, fun _ hx => hx.2, p, hinj.mono hsub,hfree.mono hsub⟩

theorem partition_mixing_nonnegative {A B : Set ℤ} (hB : ThreePermutableNonnegative B)
    (hAB : ∀ n : ℤ, 0 ≤ n → (n ∈ A ↔ n ∉ B))
    (q r : ℤ) (hq : 1 ≤ q) (K : ℕ) :
    ∃ X : ℤ, ∀ T : ℤ, X ≤ T → K < (classPoints A q r T).card := by
  apply partition_mixing (positive_restriction hB) _ q r hq K
  intro n hn
  simpa only [Set.mem_inter_iff, Set.mem_Ioi, hn, and_true] using hAB n hn.le

/-- The paper's colouring condition on each block away from the finite exception set. -/
def BlockResidueColouring {α : Type*} (c : ℤ → α) (x : ℕ → ℤ) (m : ℤ)
    (E : Set ℤ) : Prop :=
  ∀ j : ℕ, ∀ n n' : ℤ, x j ≤ n → n < x (j+1) → x j ≤ n' → n' < x (j+1) →
    n ∉ E → n' ∉ E → n%m = n'%m → c n = c n'

/-- TeX cor:blocks: all infinite colour classes fail 3-permutability. -/
theorem block_colouring_obstruction {α : Type*} (c : ℤ → α) (v : α) (x : ℕ → ℤ)
    (hx : StrictMono x) (hx₀ : 0 < x 0) {m K : ℤ} (hm : 1 ≤ m) (hK : 0 ≤ K)
    (hgap : ∀ j, 2*x j-K ≤ x (j+1)) {E : Set ℤ} (hE : E.Finite)
    (hcol : BlockResidueColouring c x m E) :
    ¬ ThreePermutable {n : ℤ | 0 < n ∧ c n = v} := by
  intro hS
  let S := {n : ℤ | 0 < n ∧ c n = v}
  obtain ⟨e,he⟩ := hE.bddAbove
  have hunb := unbounded_of_positive_infinite hS.1 (fun _ hn => hn.1)
  have hxstep (j : ℕ) : (j : ℤ) + x 0 ≤ x j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := hx (Nat.lt_succ_self j)
      change x j < x (j+1) at h
      change ((j+1 : ℕ) : ℤ) + x 0 ≤ x (j+1)
      omega
  have hblock (n : ℤ) (hn : x 0 ≤ n) :
      ∃ j, x j ≤ n ∧ n < x (j+1) := by
    have hex : ∃ k : ℕ, n < x k := by
      use (n-x 0+1).toNat
      have hk := hxstep (n-x 0+1).toNat
      rw [Int.toNat_of_nonneg (by omega)] at hk
      omega
    have hs := Nat.find_spec hex
    have hp : Nat.find hex ≠ 0 := fun h => (not_lt_of_ge hn) (by simpa only [h] using hs)
    let j := Nat.find hex-1
    have hj : j+1 = Nat.find hex := by dsimp [j]; omega
    use j
    exact ⟨le_of_not_gt (Nat.find_min hex (by omega)), by rwa [hj]⟩
  let P (r : Fin (m.toNat)) (T : ℤ) :=
    ∃ j : ℕ, x j = T ∧ ∀ n : ℤ, T ≤ n → n < x (j+1) → n%m = (r.val:ℤ) → n ∈ S
  have hmp : m.toNat = (m.toNat-1)+1 := by omega
  have hcof : ∀ X : ℤ, ∃ T : ℤ, X < T ∧ ∃ r, P r T := by
    intro X
    let i := (max X e-x 0+1).toNat
    have hix : max X e < x i := by
      have h := hxstep i
      have hj : (i : ℤ) = max 0 (max X e-x 0+1) := by dsimp [i]; omega
      omega
    obtain ⟨n,hn,hni⟩ := hunb (x i)
    obtain ⟨j,hj,hj'⟩ := hblock n ((hx.monotone (Nat.zero_le i)).trans hni.le)
    have hij : i ≤ j := by
      by_contra! h
      exact (not_lt_of_ge (hx.monotone (show j+1 ≤ i by omega))) (hni.trans hj')
    have hjbig := hix.trans_le (hx.monotone hij)
    have hrnon : 0 ≤ n%m := Int.emod_nonneg _ (by omega)
    have hrlt : n%m < m := Int.emod_lt_of_pos _ (by omega)
    let r : Fin m.toNat := ⟨(n%m).toNat, by omega⟩
    have hre : (r.val : ℤ) = n%m := Int.toNat_of_nonneg hrnon
    refine ⟨x j, by omega, r, j, rfl, ?_⟩
    intro n' h₁ h₂ h₃
    have hnpos : 0 < n' := hx₀.trans_le ((hx.monotone (Nat.zero_le j)).trans h₁)
    have hnE : n ∉ E := fun hh => (not_le_of_gt (by omega : e < n)) (he hh)
    have hnE' : n' ∉ E := fun hh => (not_le_of_gt (by omega : e < n')) (he hh)
    refine ⟨hnpos, (hcol j n' n h₁ h₂ hj hj' hnE' hnE (h₃.trans hre)).trans hn.2⟩
  let P' (r : Fin (m.toNat-1+1)) (T : ℤ) := P (Fin.cast hmp.symm r) T
  have hcof' : ∀ X : ℤ, ∃ T : ℤ, X < T ∧ ∃ r, P' r T := by
    intro X
    obtain ⟨T,hT,r,hr⟩ := hcof X
    exact ⟨T,hT,Fin.cast hmp r,by simpa [P'] using hr⟩
  obtain ⟨r,hr⟩ := cofinal_fixed_index hcof'
  let z : ℤ := (r.val : ℤ)
  obtain ⟨X,hX⟩ := residue_deficit_eventually_gt hS m z hm (K+1).toNat
  obtain ⟨T,hT,j,hj,hcomplete⟩ := hr X
  have hbound : missingPoints S m z T ⊆ Finset.Icc (x (j+1)) (2*T) := by
    intro n hn
    obtain ⟨hl,hu,hres,hnot⟩ := mem_missingPoints.mp hn
    apply Finset.mem_Icc.mpr ⟨?_,hu⟩
    by_contra! hlt
    apply hnot (hcomplete n hl hlt ?_)
    have he : 0 ≤ z ∧ z < m := by
      have hrlt := r.isLt
      change 0 ≤ (r.val:ℤ) ∧ (r.val:ℤ) < m
      omega
    have h := Int.emod_add_mul_ediv (n-z) m
    rw [hres,zero_add] at h
    have hn' : n = z + m*((n-z)/m) := by omega
    calc
      n % m = (z + m*((n-z)/m))%m := congrArg (· % m) hn'
      _ = z := by rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt he.1 he.2]
      _ = ((Fin.cast hmp.symm r).val:ℤ) := rfl
  have hd := Finset.card_le_card hbound
  have hsize : (Finset.Icc (x (j+1)) (2*T)).card ≤ (K+1).toNat := by
    rw [Int.card_Icc]
    have hh := hgap j
    omega
  exact (not_le_of_gt (hX T hT.le)) (hd.trans hsize)

end ResidueDeficits

#print axioms ResidueDeficits.partition_mixing
#print axioms ResidueDeficits.partition_mixing_nonnegative
#print axioms ResidueDeficits.block_colouring_obstruction
