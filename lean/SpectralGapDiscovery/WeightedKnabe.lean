import SpectralGapDiscovery.Autocorrelation
import SpectralGapDiscovery.SobolevVariance
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# The product-weight finite-size criterion on a periodic cubic lattice

Edges are given by their base vertex and positive coordinate direction. Local
weights are extended by zero before periodization. The hypothesis `2ℓ < L`
ensures that a one-dimensional overlap is an ordinary zero-padded correlation.
-/

namespace SpectralGapDiscovery

open Finset BigOperators

noncomputable section

abbrev Torus (D L : ℕ) := Fin D → Fin L
abbrev TorusEdge (D L : ℕ) := Torus D L × Fin D

/-- Positive unit step in a coordinate of the torus. -/
def axisStep {D L : ℕ} [NeZero L] (j : Fin D) : Torus D L := Pi.single j 1

/-- The endpoint opposite the base vertex of a positively oriented edge. -/
def edgeTip {D L : ℕ} [NeZero L] (e : TorusEdge D L) := e.1 + axisStep e.2

/-- Edges with disjoint supports act on disjoint tensor factors. -/
def EdgesDisjoint {D L : ℕ} [NeZero L] (e f : TorusEdge D L) : Prop :=
  e.1 ≠ f.1 ∧ e.1 ≠ edgeTip f ∧ edgeTip e ≠ f.1 ∧ edgeTip e ≠ edgeTip f

private def window {m L : ℕ} (f : Fin m → ℝ) (x : Fin L) : ℝ :=
  if h : x.val < m then f ⟨x.val,h⟩ else 0

private lemma window_sum_mul {m L : ℕ} (hm : m ≤ L) (f : Fin m → ℝ) (g : Fin L → ℝ) :
    (∑ i : Fin L, window f i * g i) = ∑ j : Fin m, f j * g (j.castLE hm) := by
  let inc : Fin m ↪ Fin L := ⟨fun j => j.castLE hm, fun _ _ h => Fin.ext (congrArg (Fin.val (n := L)) h)⟩
  have hs : ∑ i : Fin L, window f i * g i =
      ∑ i ∈ Finset.univ.map inc, window f i * g i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hn : ¬ i.val < m := fun h => hi (Finset.mem_map.mpr
      ⟨⟨i.val,h⟩,mem_univ _,Fin.ext rfl⟩)
    simp [window, hn]
  rw [hs,Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (if h : i.val < m then f ⟨i.val,h⟩ else 0) * _ = _
  rw [dite_eq_left i.isLt]
  rfl

private def signedShift {L : ℕ} (x : Fin L) : ℤ :=
  if 2*x.val ≤ L then (x.val : ℤ) else (x.val:ℤ)-L

private def periodicCorr {m n L : ℕ} (f : Fin m → ℝ) (g : Fin n → ℝ) (s : Fin L) : ℝ :=
  ∑ i, window f i * window g (i+s)

private theorem periodicCorr_eq {m n L ℓ : ℕ} (hm : m ≤ ℓ+1) (hn : n ≤ ℓ+1) (hL : 2*ℓ < L)
    (f : Fin m → ℝ) (g : Fin n → ℝ) (s : Fin L) :
    periodicCorr f g s = corr m n f g (signedShift s) := by
  have hmL : m ≤ L := by omega
  rw [periodicCorr,window_sum_mul hmL]
  unfold corr
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold window signedShift
  rw [Fin.val_add_eq_ite]
  simp only [Fin.val_castLE]
  by_cases h : 2*s.val ≤ L <;> simp only [h,ite_true,ite_false]
  all_goals split_ifs
  all_goals try split
  all_goals try simp only [mul_zero]
  all_goals first | rfl | (exfalso; omega) | (apply congrArg (fun j => f i * g j); apply Fin.ext; dsimp; omega)

private lemma sum_window {m L : ℕ} (hm : m ≤ L) (f : Fin m → ℝ) :
    ∑ i : Fin L, window f i = S_seq f := by simpa [S_seq] using window_sum_mul hm f (fun _ => 1)

private lemma signedShift_zero {L : ℕ} [NeZero L] :
    signedShift (0 : Fin L) = 0 := by simp [signedShift]

private lemma signedShift_eq_zero_iff {L : ℕ} [NeZero L] (x : Fin L) :
    signedShift x = 0 ↔ x = 0 := by
  refine ⟨fun h => Fin.ext ?_, fun h => h ▸ signedShift_zero⟩
  simp only [Fin.val_zero]
  unfold signedShift at h; split at h <;> omega

private lemma signedShift_one {L : ℕ} [NeZero L] (hL : 3 ≤ L) : signedShift (1 : Fin L) = 1 := by
  have h1 : (1 : Fin L).val = 1 := by change 1 % L = 1; exact Nat.mod_eq_of_lt (by omega)
  unfold signedShift; rw [h1,ite_eq_left (by omega)]; norm_num

private lemma signedShift_neg_one {L : ℕ} [NeZero L] (hL : 3 ≤ L) : signedShift (-1 : Fin L) = -1 := by
  have h1 : (1 : Fin L).val = 1 := by change 1 % L = 1; exact Nat.mod_eq_of_lt (by omega)
  have h := Fin.intCast_val_sub_eq_sub_add_ite (0 : Fin L) 1
  have hne : ¬ (1 : Fin L) ≤ 0 := by change ¬ (1 : Fin L).val ≤ (0 : Fin L).val; rw [h1,Fin.val_zero]; decide
  rw [ite_eq_right hne] at h
  simp only [zero_sub, Fin.val_zero, h1, Nat.cast_zero,Nat.cast_one,zero_sub] at h
  unfold signedShift
  split <;> omega

/-- Product weight of the edge `e` in the box based at `t`. -/
def boxWeight {D L ℓ : ℕ} [NeZero L] (c : Fin ℓ → ℝ) (d : Fin (ℓ+1) → ℝ)
    (t : Torus D L) (e : TorusEdge D L) : ℝ :=
  ∏ i, if i = e.2 then window c (e.1 i - t i) else window d (e.1 i - t i)

private lemma prod_axis {D : ℕ} (j : Fin D) (a b : ℝ) :
    (∏ i, if i = j then a else b) = a * b^(D-1) := by
  rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin D)) _ (mem_univ j)]
  simp [Finset.prod_congr rfl
    (fun (i : Fin D) (hi : i ∈ Finset.univ.erase j) => ite_eq_right (Finset.mem_erase.mp hi).1 :
      ∀ i ∈ Finset.univ.erase j, (if i=j then a else b) = b)]

private lemma prod_two_axes {D : ℕ} {j k : Fin D} (hjk : j ≠ k) (a b u : ℝ) :
    (∏ i, if i=j then a else if i=k then b else u) = a*b*u^(D-2) := by
  classical
  let f := fun i : Fin D => if i=j then a else if i=k then b else u
  have hk : k ∈ (Finset.univ : Finset (Fin D)).erase j := by simp [hjk.symm]
  change ∏ i, f i = _
  rw [← Finset.mul_prod_erase Finset.univ f (mem_univ j),← Finset.mul_prod_erase _ f hk]
  have hrest : ∏ i ∈ (Finset.univ.erase j).erase k, f i =
      ∏ _i ∈ (Finset.univ.erase j).erase k, u := by
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [mem_erase] at hi
    simp [f,hi.1,hi.2.1]
  rw [hrest,Finset.prod_const,Finset.card_erase_of_mem hk,Finset.card_erase_of_mem (mem_univ j)]
  simp [f,hjk.symm,mul_assoc,show D-1-1 = D-2 by omega]

theorem sum_boxWeight {D L ℓ : ℕ} [NeZero L] (hl : ℓ+1 ≤ L)
    (c : Fin ℓ → ℝ) (d : Fin (ℓ+1) → ℝ) (e : TorusEdge D L) :
    ∑ t : Torus D L, boxWeight c d t e = S_seq c * S_seq d^(D-1) := by
  unfold boxWeight
  rw [← Fintype.prod_sum (fun (i : Fin D) (x : Fin L) => if i=e.2 then window c (e.1 i-x) else window d (e.1 i-x))]
  refine Eq.trans (Finset.prod_congr rfl fun i _ => ?_) (prod_axis e.2 (S_seq c) (S_seq d))
  split_ifs with h
  · exact (Equiv.subLeft (e.1 i)).sum_comp _ |>.trans (sum_window (by omega) c)
  · exact (Equiv.subLeft (e.1 i)).sum_comp _ |>.trans (sum_window hl d)

/-- Coefficient of an ordered pair of edges in the sum of weighted squares. -/
def boxOverlap {D L ℓ : ℕ} [NeZero L] (c : Fin ℓ → ℝ) (d : Fin (ℓ+1) → ℝ)
    (e f : TorusEdge D L) : ℝ := ∑ t, boxWeight c d t e * boxWeight c d t f

private lemma sum_window_pair {m n L ℓ : ℕ} [NeZero L] (hm : m ≤ ℓ+1) (hn : n ≤ ℓ+1)
    (hL : 2*ℓ < L) (u : Fin m → ℝ) (v : Fin n → ℝ) (x y : Fin L) :
    (∑ t, window u (x-t) * window v (y-t)) = corr m n u v (signedShift (y-x)) := by
  rw [← periodicCorr_eq hm hn hL]
  unfold periodicCorr
  convert (Equiv.subLeft x).sum_comp (fun i => window u i * window v (i+(y-x))) using 2 with t
  change window u (x-t) * window v (y-t) = window u (x-t) * window v ((x-t)+(y-x))
  rw [show x-t+(y-x) = y-t by abel]

private def axisCorr {D ℓ : ℕ} (c : Fin ℓ → ℝ) (d : Fin (ℓ+1) → ℝ)
    (j k i : Fin D) (s : ℤ) : ℝ :=
  if i=j then (if i=k then corr _ _ c c s else corr _ _ c d s)
  else (if i=k then corr _ _ d c s else corr _ _ d d s)

private theorem boxOverlap_factor {D L ℓ : ℕ} [NeZero L] (hL : 2*ℓ < L)
    (c : Fin ℓ → ℝ) (d : Fin (ℓ+1) → ℝ) (e f : TorusEdge D L) :
    boxOverlap c d e f = ∏ i, axisCorr c d e.2 f.2 i (signedShift (f.1 i - e.1 i)) := by
  let F := fun (i : Fin D) (x : Fin L) =>
    (if i=e.2 then window c (e.1 i-x) else window d (e.1 i-x)) *
    (if i=f.2 then window c (f.1 i-x) else window d (f.1 i-x))
  have ht : boxOverlap c d e f = ∑ t : Torus D L, ∏ i, F i (t i) := by
    unfold boxOverlap boxWeight; simp only [F, Finset.prod_mul_distrib]
  rw [ht,← Fintype.prod_sum F]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold F axisCorr
  by_cases a : i=e.2 <;> by_cases b : i=f.2 <;> simp (disch := assumption) only [ite_eq_left,ite_eq_right] <;>
    exact sum_window_pair (ℓ := ℓ) (by omega) (by omega) hL _ _ _ _

section Overlaps

variable {D L ℓ : ℕ} [NeZero L] {c : Fin ℓ → ℝ} {d : Fin (ℓ+1) → ℝ}

theorem boxOverlap_diag (hL : 2*ℓ < L) (e : TorusEdge D L) :
    boxOverlap c d e e = K0 D c d := by
  rw [boxOverlap_factor hL,K0, ← prod_axis e.2 (Q_seq c) (Q_seq d)]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i=e.2 <;> simp [axisCorr,h,signedShift_zero,corr_same_zero,Q_seq]

private lemma axisCorr_nonneg (hc : SymmUnimodal ℓ c) (hd : SymmUnimodal (ℓ+1) d)
    (j k i : Fin D) (s : ℤ) : 0 ≤ axisCorr c d j k i s := by
  unfold axisCorr
  split_ifs <;> apply corr_nonneg <;> first | exact hc.nonneg | exact hd.nonneg

private lemma corr_le_Q {n : ℕ} {u : Fin n → ℝ} (hu : SymmUnimodal n u) (s : ℤ) :
    corr n n u u s ≤ Q_seq u :=
  (corr_same_mono hu hu (s := s) (t := 0) (by simp)).trans_eq (corr_same_zero _)

private lemma corr_le_A {n : ℕ} {u : Fin n → ℝ} (hu : SymmUnimodal n u)
    {s : ℤ} (hs : s ≠ 0) : corr n n u u s ≤ A_seq u := by
  apply (corr_same_mono hu hu (t := 1) _).trans_eq (corr_same_one _)
  rw [abs_one, le_abs]; omega

private lemma boxOverlap_perp_le (hL : 2*ℓ < L) (hc : SymmUnimodal ℓ c)
    (hd : SymmUnimodal (ℓ+1) d) {e f : TorusEdge D L} (hef : e.2 ≠ f.2) :
    boxOverlap c d e f ≤ K3 D c d := by
  rw [boxOverlap_factor hL]
  unfold K3
  rw [sq,← prod_two_axes hef]
  apply Finset.prod_le_prod₀ (fun i _ => axisCorr_nonneg hc hd _ _ i _)
  intro i _
  by_cases a : i=e.2 <;> by_cases b : i=f.2 <;> simp (disch := assumption) only [axisCorr,ite_eq_left,ite_eq_right]
  · exact False.elim (hef (a.symm.trans b))
  · exact (corr_shifted_le_zero hc hd _).trans_eq (corr_shifted_zero _ _)
  · rw [corr_swap]; exact (corr_shifted_le_zero hc hd _).trans_eq (corr_shifted_zero _ _)
  · exact corr_le_Q hd _

private lemma boxOverlap_parallel_le (hL : 2*ℓ < L) (hc : SymmUnimodal ℓ c)
    (hd : SymmUnimodal (ℓ+1) d) {e f : TorusEdge D L} (hef : e.2 = f.2) (hne : e ≠ f) :
    boxOverlap c d e f ≤ max (K1 D c d) (K2 D c d) := by
  have hbase : e.1 ≠ f.1 := fun h => hne (Prod.ext h hef)
  obtain ⟨k,hk⟩ : ∃ k, f.1 k ≠ e.1 k := by
    by_contra! h; exact hbase (funext h).symm
  have hs : signedShift (f.1 k-e.1 k) ≠ 0 := by
    simpa [signedShift_eq_zero_iff,sub_eq_zero] using hk
  rw [boxOverlap_factor hL,← hef]
  by_cases h : k=e.2
  · apply le_trans _ (le_max_left ..)
    unfold K1
    rw [← prod_axis k]
    apply Finset.prod_le_prod₀ (fun i _ => axisCorr_nonneg hc hd _ _ i _)
    intro i _
    by_cases hi : i=k
    · subst i; simpa [axisCorr,h] using corr_le_A hc hs
    · simpa [axisCorr,← h,hi] using corr_le_Q hd (signedShift (f.1 i-e.1 i))
  · apply le_trans _ (le_max_right ..)
    unfold K2
    rw [← prod_two_axes (Ne.symm h)]
    apply Finset.prod_le_prod₀ (fun i _ => axisCorr_nonneg hc hd _ _ i _)
    intro i _
    by_cases a : i=e.2 <;> by_cases b : i=k <;> simp (disch := assumption) only [axisCorr,ite_eq_left,ite_eq_right]
    · exact False.elim (h (b.symm.trans a))
    · exact corr_le_Q hc _
    · subst i; exact corr_le_A hd hs
    · exact corr_le_Q hd _

theorem boxOverlap_le_K3 (hL : 2*ℓ < L) (hc : SymmUnimodal ℓ c) (hd : SymmUnimodal (ℓ+1) d)
    (hK : max (K1 D c d) (K2 D c d) ≤ K3 D c d) {e f : TorusEdge D L} (hne : e ≠ f) :
    boxOverlap c d e f ≤ K3 D c d := by
  by_cases h : e.2=f.2
  · exact (boxOverlap_parallel_le hL hc hd h hne).trans hK
  · exact boxOverlap_perp_le hL hc hd h

end Overlaps

/-- Translation by one edge along its own orientation. -/
def nextEdge {D L : ℕ} [NeZero L] : TorusEdge D L ≃ TorusEdge D L where
  toFun e := (edgeTip e,e.2)
  invFun e := (e.1-axisStep e.2,e.2)
  left_inv := by rintro ⟨x,j⟩; simp [edgeTip]
  right_inv := by rintro ⟨x,j⟩; simp [edgeTip]

private lemma step_apply {D L : ℕ} [NeZero L] (j i : Fin D) :
    axisStep (L := L) j i = if i=j then 1 else 0 := by
  by_cases h : i=j <;> simp [axisStep,h]

theorem boxOverlap_next {D L ℓ : ℕ} [NeZero L] (hL : 2*ℓ < L) (h3 : 3 ≤ L)
    (c : Fin ℓ → ℝ) (d : Fin (ℓ+1) → ℝ) (e : TorusEdge D L) :
    boxOverlap c d e (nextEdge e) = K1 D c d := by
  refine (boxOverlap_factor hL c d e (nextEdge e)).trans (Eq.trans ?_ (prod_axis e.2 (A_seq c) (Q_seq d)))
  apply Finset.prod_congr rfl
  intro i _
  simp only [nextEdge,Equiv.coe_fn_mk,edgeTip,Pi.add_apply,add_sub_cancel_left]
  rw [step_apply (L := L) e.2 i]
  unfold axisCorr
  by_cases h : i=e.2
  · simp only [ite_eq_left h,signedShift_one h3]; exact corr_same_one c
  · simp only [ite_eq_right h,signedShift_zero]; exact corr_same_zero d

private def cornerPoint {D L : ℕ} [NeZero L] (e : TorusEdge D L) (b : Bool) : Torus D L :=
  e.1 + (if b then axisStep e.2 else 0)

private lemma boxOverlap_corner {D L ℓ : ℕ} [NeZero L] (hL : 2*ℓ < L) (h3 : 3 ≤ L)
    {c : Fin ℓ → ℝ} {d : Fin (ℓ+1) → ℝ} (hc : SymmUnimodal ℓ c)
    (hd : SymmUnimodal (ℓ+1) d) {e f : TorusEdge D L} (hne : e.2 ≠ f.2)
    {b v : Bool} (h : cornerPoint e b = cornerPoint f v) :
    boxOverlap c d e f = K3 D c d := by
  rw [boxOverlap_factor hL,K3,sq,← prod_two_axes hne]
  apply Finset.prod_congr rfl
  intro i _
  have hs : f.1 i-e.1 i = (if b then axisStep e.2 i else 0) -
      (if v then axisStep f.2 i else 0) := by
    let a : Fin L := if b then axisStep e.2 i else 0
    let z : Fin L := if v then axisStep f.2 i else 0
    have hi : e.1 i+a = f.1 i+z := by
      cases b <;> cases v <;> exact congrFun h i
    change f.1 i-e.1 i=a-z
    calc f.1 i-e.1 i = (e.1 i+a-z)-e.1 i := by rw [hi,add_sub_cancel_right]
         _ = a-z := by abel
  rw [hs,step_apply (L := L) e.2 i,step_apply (L := L) f.2 i]
  have hcd0 := corr_shifted_zero c d
  have hcd1 := (corr_shifted_one_eq_zero hc hd).trans hcd0
  have hdc0 := (corr_swap _ _ c d 0).trans (by simpa using hcd0)
  have hdc1 := (corr_swap _ _ c d (-1)).trans (by simpa using hcd1)
  by_cases a : i=e.2
  · have a' : i≠f.2 := fun z => hne (a.symm.trans z)
    cases b <;> cases v <;> simp only [axisCorr,ite_eq_left a,ite_eq_right a',Bool.false_eq_true,
      ite_true,ite_false,sub_zero,signedShift_zero,signedShift_one h3] <;> assumption
  · by_cases z : i=f.2
    · cases b <;> cases v <;> simp only [axisCorr,ite_eq_right a,ite_eq_left z,Bool.false_eq_true,
        ite_true,ite_false,sub_zero,zero_sub,signedShift_zero,signedShift_neg_one h3] <;> assumption
    · cases b <;> cases v <;> simp [axisCorr,a,z,signedShift_zero,corr_same_zero,Q_seq]

private theorem boxOverlap_touch {D L ℓ : ℕ} [NeZero L] (hL : 2*ℓ < L) (h3 : 3 ≤ L)
    {c : Fin ℓ → ℝ} {d : Fin (ℓ+1) → ℝ} (hc : SymmUnimodal ℓ c)
    (hd : SymmUnimodal (ℓ+1) d) {e f : TorusEdge D L}
    (hne : e ≠ f) (hn : nextEdge e ≠ f) (hp : nextEdge f ≠ e)
    (ht : ¬EdgesDisjoint e f) : boxOverlap c d e f = K3 D c d := by
  by_cases hj : e.2=f.2
  · exfalso; apply ht
    refine ⟨fun h => hne (Prod.ext h hj),fun h => hp (Prod.ext h.symm hj.symm),
      fun h => hn (Prod.ext h hj),?_⟩
    intro h; apply hne; apply Prod.ext _ hj
    exact add_right_cancel (by simpa only [edgeTip,hj] using h)
  · unfold EdgesDisjoint at ht
    push Not at ht
    by_cases h : e.1=f.1
    · apply boxOverlap_corner hL h3 hc hd hj (b := false) (v := false)
      simpa [cornerPoint] using h
    by_cases h' : e.1=edgeTip f
    · apply boxOverlap_corner hL h3 hc hd hj (b := false) (v := true)
      simpa [cornerPoint,edgeTip] using h'
    by_cases h'' : edgeTip e=f.1
    · apply boxOverlap_corner hL h3 hc hd hj (b := true) (v := false)
      simpa [cornerPoint,edgeTip] using h''
    exact boxOverlap_corner hL h3 hc hd hj (b := true) (v := true) (ht h h' h'')

open scoped InnerProductSpace

/-- Nearest-neighbor orthogonal projections. Only disjoint edges must commute.
A complex spin Hilbert space can be viewed over its underlying real scalars. -/
structure SpinProjectors (D L : ℕ) [NeZero L] (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] where
  term : TorusEdge D L → E →ₗ[ℝ] E
  symmetric : ∀ e x y, ⟪term e x,y⟫_ℝ = ⟪x,term e y⟫_ℝ
  idempotent : ∀ e x, term e (term e x) = term e x
  disjoint_commute : ∀ e f, EdgesDisjoint e f → ∀ x, term e (term f x) = term f (term e x)

namespace SpinProjectors

variable {D L : ℕ} [NeZero L] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (P : SpinProjectors D L E)

/-- Global Hamiltonian, a finite sum of the edge projections. -/
def hamiltonian : E →ₗ[ℝ] E := ∑ e, P.term e

/-- Common zero-energy ground state. -/
def FrustrationFree : Prop := ∃ x : E, x ≠ 0 ∧ ∀ e, P.term e x = 0

/-- Local support in a translate of the open box of side ℓ. -/
def InBox (ℓ : ℕ) (t : Torus D L) (e : TorusEdge D L) : Prop :=
  ∀ i, (e.1 i - t i).val < (if i=e.2 then ℓ else ℓ+1)

instance (ℓ : ℕ) (t : Torus D L) (e : TorusEdge D L) : Decidable (InBox ℓ t e) :=
  inferInstanceAs (Decidable (∀ i, (e.1 i-t i).val < (if i=e.2 then ℓ else ℓ+1)))

private lemma weight_zero_outside {ℓ : ℕ} (c : Fin ℓ → ℝ) (d : Fin (ℓ+1) → ℝ)
    {t : Torus D L} {e : TorusEdge D L} (h : ¬InBox ℓ t e) : boxWeight c d t e = 0 := by
  unfold InBox at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  apply Finset.prod_eq_zero (mem_univ i)
  by_cases he : i=e.2 <;> simp only [he,ite_true,ite_false] at hi ⊢ <;> simp [window,hi]

private lemma unitWeight {ℓ : ℕ} (t : Torus D L) (e : TorusEdge D L) :
    boxWeight (fun _ : Fin ℓ => 1) (fun _ => 1) t e = if InBox ℓ t e then 1 else 0 := by
  classical
  by_cases h : InBox ℓ t e
  · rw [ite_eq_left h]; apply Finset.prod_eq_one
    intro i _
    have hi := h i
    by_cases he : i=e.2 <;> simp only [he,ite_true,ite_false] at hi ⊢ <;> simp [window,hi]
  · rw [ite_eq_right h]; exact weight_zero_outside _ _ h

/-- Joint kernel of the projections in the translated open box. -/
def boxKernel (ℓ : ℕ) (t : Torus D L) : Submodule ℝ E where
  carrier := {x | ∀ e, InBox ℓ t e → P.term e x = 0}
  zero_mem' := by simp
  add_mem' hx hy e he := by rw [map_add,hx e he,hy e he,add_zero]
  smul_mem' a x hx e he := by rw [map_smul,hx e he,smul_zero]

/-- Variational lower bound for the smallest positive eigenvalue of every open box. -/
def LocalGap (ℓ : ℕ) (γ : ℝ) : Prop := ∀ t : Torus D L, ∀ y ∈ (P.boxKernel ℓ t)ᗮ,
  γ * ‖y‖^2 ≤ ∑ e, if InBox ℓ t e then ‖P.term e y‖^2 else 0

private lemma term_energy (e : TorusEdge D L) (x : E) :
    ⟪x,P.term e x⟫_ℝ = ‖P.term e x‖^2 := by
  rw [← real_inner_self_eq_norm_sq, P.symmetric,P.idempotent]

/-- Unweighted Hamiltonian in the translated open box. -/
def boxHamiltonian (ℓ : ℕ) (t : Torus D L) : E →ₗ[ℝ] E :=
  ∑ e, if InBox ℓ t e then P.term e else 0

theorem boxHamiltonian_apply (ℓ : ℕ) (t : Torus D L) (x : E) :
    P.boxHamiltonian ℓ t x = ∑ e, if InBox ℓ t e then P.term e x else 0 := by
  simp only [boxHamiltonian,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun e _ => by by_cases h : InBox ℓ t e <;> simp [h]

private lemma box_energy (ℓ : ℕ) (t : Torus D L) (x : E) :
    ⟪x,P.boxHamiltonian ℓ t x⟫_ℝ = ∑ e, if InBox ℓ t e then ‖P.term e x‖^2 else 0 := by
  rw [P.boxHamiltonian_apply,inner_sum]
  exact Finset.sum_congr rfl fun e _ => by by_cases h : InBox ℓ t e <;> simp [h,P.term_energy]

private lemma box_symmetric (ℓ : ℕ) (t : Torus D L) : (P.boxHamiltonian ℓ t).IsSymmetric := by
  intro x y
  rw [P.boxHamiltonian_apply,P.boxHamiltonian_apply,sum_inner,inner_sum]
  exact Finset.sum_congr rfl fun e _ => by by_cases h : InBox ℓ t e <;> simp [h,P.symmetric]

private lemma box_energy_nonneg (ℓ : ℕ) (t : Torus D L) (x : E) :
    0 ≤ ⟪x,P.boxHamiltonian ℓ t x⟫_ℝ := by
  rw [P.box_energy]
  apply Finset.sum_nonneg; intro e _; split <;> positivity

theorem boxKernel_eq_ker (ℓ : ℕ) (t : Torus D L) :
    P.boxKernel ℓ t = LinearMap.ker (P.boxHamiltonian ℓ t) := by
  ext x
  change (∀ e, InBox ℓ t e → P.term e x=0) ↔ P.boxHamiltonian ℓ t x=0
  constructor
  · intro h; rw [P.boxHamiltonian_apply]
    exact Finset.sum_eq_zero fun e _ => by by_cases he : InBox ℓ t e <;> simp [he,h]
  · intro h e he
    have hz := (P.box_energy ℓ t x).symm
    rw [h,inner_zero_right] at hz
    have hz' := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => show 0 ≤ (if InBox ℓ t i then ‖P.term i x‖^2 else 0) by split <;> positivity)).mp hz e (mem_univ _)
    simpa [he] using hz'

/-- The eigenvalue formulation of the local hypothesis implies its variational
form, including boxes with a degenerate ground space. -/
theorem localGap_of_box_eigenvalues [FiniteDimensional ℝ E] {ℓ : ℕ} {γ : ℝ}
    (hgap : ∀ t : Torus D L, ∀ μ : ℝ, 0 < μ → ∀ y : E, y ≠ 0 →
      P.boxHamiltonian ℓ t y = μ • y → γ ≤ μ) : P.LocalGap ℓ γ := by
  intro t x hx
  let H := P.boxHamiltonian ℓ t
  let sym := P.box_symmetric ℓ t
  let b := sym.eigenvectorBasis rfl
  let μ := sym.eigenvalues rfl
  rw [← P.box_energy,← real_inner_self_eq_norm_sq,← b.sum_inner_mul_inner x x,
    ← b.sum_inner_mul_inner x (P.boxHamiltonian ℓ t x),Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : H (b i) = μ i • b i := sym.apply_eigenvectorBasis rfl i
  have hni : b i ≠ 0 := b.toBasis.ne_zero i
  have hii : ⟪b i,H x⟫_ℝ = μ i*⟪b i,x⟫_ℝ := by rw [← sym,hi,real_inner_smul_left]
  change γ * (⟪x,b i⟫_ℝ * ⟪b i,x⟫_ℝ) ≤ ⟪x,b i⟫_ℝ * ⟪b i,H x⟫_ℝ
  rw [hii,real_inner_comm (b i) x]
  by_cases hz : μ i=0
  · have hk : b i ∈ P.boxKernel ℓ t := by
      rw [P.boxKernel_eq_ker]; change H (b i)=0; rw [hi,hz,zero_smul]
    have horth : ⟪b i,x⟫_ℝ=0 := hx _ hk
    simp [horth]
  · have hn := P.box_energy_nonneg ℓ t (b i)
    change 0 ≤ ⟪b i,H (b i)⟫_ℝ at hn
    rw [hi,real_inner_smul_right,real_inner_self_eq_norm_sq] at hn
    have hp := lt_of_le_of_ne ((mul_nonneg_iff_of_pos_right (sq_pos_of_pos (norm_pos_iff.mpr hni))).mp hn) (Ne.symm hz)
    have hγ := hgap t (μ i) hp (b i) hni hi
    nlinarith only [mul_nonneg (sub_nonneg.mpr hγ) (sq_nonneg ⟪b i,x⟫_ℝ)]

private lemma disjoint_inner {e f : TorusEdge D L} (h : EdgesDisjoint e f) (x : E) :
    0 ≤ ⟪P.term e x,P.term f x⟫_ℝ := by
  have heq : ⟪P.term e (P.term f x),P.term e (P.term f x)⟫_ℝ = ⟪P.term e x,P.term f x⟫_ℝ := by
    rw [P.symmetric,P.idempotent,P.disjoint_commute e f h,P.symmetric,P.idempotent,
      ← P.symmetric]
    exact real_inner_comm ..
  rw [← heq,real_inner_self_eq_norm_sq]; positivity

private def weightedAction {ℓ : ℕ} (c : Fin ℓ → ℝ) (d : Fin (ℓ+1) → ℝ)
    (t : Torus D L) (x : E) : E := ∑ e, boxWeight c d t e • P.term e x

private lemma sum_weighted {ι κ : Type*} [Fintype ι] [Fintype κ] (w : ι → κ → ℝ)
    (z : κ → ℝ) (A : ℝ) (h : ∀ e, ∑ t, w t e = A) :
    (∑ t, ∑ e, w t e * z e) = A * ∑ e, z e := by
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by rw [← Finset.sum_mul,h]

private theorem local_weighted_bound [FiniteDimensional ℝ E] {ℓ : ℕ} (hl : ℓ+1 ≤ L)
    (hpos : 0 < ℓ) {γ : ℝ} (hγ : 0 < γ) (hg : P.LocalGap ℓ γ)
    (c : Fin ℓ → ℝ) (d : Fin (ℓ+1) → ℝ) (x : E) :
    γ * K4 D c d * (∑ e, ‖P.term e x‖^2) ≤ ∑ t, ‖P.weightedAction c d t x‖^2 := by
  classical
  let A := S_seq c * S_seq d^(D-1)
  let m := (ℓ : ℝ)*((ℓ : ℝ)+1)^(D-1)
  let a := A/m
  have hm : 0 < m := by dsimp [m]; positivity
  let energy := fun t : Torus D L => ∑ e : TorusEdge D L,
    if InBox ℓ t e then ‖P.term e x‖^2 else 0
  have hE : ∑ t, energy t = m * ∑ e, ‖P.term e x‖^2 := by
    convert sum_weighted (boxWeight (fun _ : Fin ℓ => 1) (fun _ => 1))
      (fun e => ‖P.term e x‖^2) m (fun e => ?_) using 1
    · simp [energy,unitWeight,ite_mul]
    · simpa [m,S_seq] using sum_boxWeight hl (fun _ : Fin ℓ => (1:ℝ)) (fun _ => 1) e
  have hA := sum_weighted (boxWeight c d) (fun e => ‖P.term e x‖^2) A (sum_boxWeight hl c d)
  have local_est (t : Torus D L) :
      2*(γ*a)*(∑ e,boxWeight c d t e*‖P.term e x‖^2) - γ*a^2*energy t ≤
        ‖P.weightedAction c d t x‖^2 := by
    let U := P.boxKernel ℓ t
    let y := x-U.starProjection x
    have hy : y ∈ Uᗮ := U.sub_starProjection_mem_orthogonal x
    have hk : ∀ e, InBox ℓ t e → P.term e (U.starProjection x) = 0 := U.starProjection_apply_mem x
    have hterm (e) (he : InBox ℓ t e) : P.term e y=P.term e x := by
      change P.term e (x-_) = _; rw [map_sub,hk e he,sub_zero]
    have hyE : γ*‖y‖^2 ≤ energy t := by
      apply (hg t y hy).trans_eq
      exact Finset.sum_congr rfl fun e _ => by
        by_cases he : InBox ℓ t e <;> simp [he,hterm]
    have hinner : ⟪y,P.weightedAction c d t x⟫_ℝ = ∑ e, boxWeight c d t e * ‖P.term e x‖^2 := by
      unfold weightedAction
      rw [inner_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [real_inner_smul_right]
      by_cases he : InBox ℓ t e
      · rw [← hterm e he,P.term_energy]
      · simp [weight_zero_outside c d he]
    have hn := real_inner_self_nonneg (x := P.weightedAction c d t x - (γ*a) • y)
    rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_smul_right,real_inner_smul_left,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq,real_inner_comm y (P.weightedAction c d t x),hinner] at hn
    nlinarith [mul_nonneg (mul_nonneg hγ.le (sq_nonneg a)) (sub_nonneg.mpr hyE)]
  have hv := Finset.sum_le_sum (s := Finset.univ) (fun t _ => local_est t)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,hA,hE] at hv
  apply le_trans (le_of_eq ?_) hv
  unfold K4
  dsimp [a,A,m] at *
  rw [show 2*(D-1) = (D-1)*2 by omega,pow_mul]
  field_simp
  ring

private lemma weighted_norm_sum {ℓ : ℕ} (c : Fin ℓ → ℝ) (d : Fin (ℓ+1) → ℝ) (x : E) :
    (∑ t, ‖P.weightedAction c d t x‖^2) =
      ∑ e, ∑ f, boxOverlap c d e f * ⟪P.term e x,P.term f x⟫_ℝ := by
  have expand (t : Torus D L) : ‖P.weightedAction c d t x‖^2 =
      ∑ e, ∑ f, boxWeight c d t e * boxWeight c d t f * ⟪P.term e x,P.term f x⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [weightedAction,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,mul_assoc]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by rw [real_inner_comm (P.term f x) (P.term e x)]
  simp_rw [expand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  simp only [boxOverlap,Finset.sum_mul]

theorem hamiltonian_apply (x : E) : P.hamiltonian x = ∑ e,P.term e x := by
  simp [hamiltonian,LinearMap.sum_apply]

private lemma global_norm_sum (x : E) : ‖P.hamiltonian x‖^2 =
    ∑ e,∑ f, ⟪P.term e x,P.term f x⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq,P.hamiltonian_apply]
  simp only [sum_inner,inner_sum]
  exact Finset.sum_comm

private lemma global_energy (x : E) : ⟪x,P.hamiltonian x⟫_ℝ = ∑ e, ‖P.term e x‖^2 := by
  rw [P.hamiltonian_apply,inner_sum]; simp only [P.term_energy]

private theorem global_weighted_bound {ℓ : ℕ} (hL : 2*ℓ < L) (h3 : 3 ≤ L)
    {c : Fin ℓ → ℝ} {d : Fin (ℓ+1) → ℝ} (hc : SymmUnimodal ℓ c)
    (hd : SymmUnimodal (ℓ+1) d) (hK : max (K1 D c d) (K2 D c d) ≤ K3 D c d) (x : E) :
    (∑ t, ‖P.weightedAction c d t x‖^2) ≤ K3 D c d * ‖P.hamiltonian x‖^2 +
      (K0 D c d + K3 D c d - 2*K1 D c d) * (∑ e, ‖P.term e x‖^2) := by
  classical
  let δ := K3 D c d - K1 D c d
  let N := fun e => ‖P.term e x‖^2
  let I := fun e f => ⟪P.term e x,P.term f x⟫_ℝ
  let W := boxOverlap c d (D := D) (L := L)
  let pen := fun e f => if nextEdge e=f then (δ/2)*(N e+N f) else 0
  have hδ : 0 ≤ δ := sub_nonneg.mpr ((le_max_left ..).trans hK)
  have hn (e f) : 0 ≤ pen e f := by dsimp [pen,N]; split <;> positivity
  have adj (e f) (h : nextEdge e=f) : 0 ≤ (K3 D c d-W e f)*I e f+pen e f := by
    have hi := real_inner_self_nonneg (x := P.term e x+P.term f x)
    rw [inner_add_left,inner_add_right,inner_add_right,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq,real_inner_comm (P.term e x) (P.term f x)] at hi
    have hw : W e f = K1 D c d := h ▸ boxOverlap_next hL h3 c d e
    rw [hw]
    change 0 ≤ δ*I e f + (if nextEdge e=f then _ else _)
    rw [ite_eq_left h]
    dsimp [I,N]
    nlinarith [mul_nonneg hδ hi]
  have pointwise (e f) :
      W e f*I e f ≤ K3 D c d*I e f +
        (if e=f then (K0 D c d-K3 D c d)*N e else 0) + pen e f + pen f e := by
    by_cases he : e=f
    · subst f
      have hw : W e e=K0 D c d := boxOverlap_diag hL e
      have hii : I e e=N e := real_inner_self_eq_norm_sq _
      rw [hw,hii,ite_eq_left rfl]; linarith [hn e e]
    rw [ite_eq_right he]
    by_cases h : nextEdge e=f
    · linarith [adj e f h,hn f e]
    by_cases h' : nextEdge f=e
    · have hw : W f e=W e f := by simp only [W,boxOverlap,mul_comm]
      have hi : I f e=I e f := real_inner_comm ..
      have ha := adj f e h'; rw [hw,hi] at ha; linarith [hn e f]
    by_cases hdis : EdgesDisjoint e f
    · have hw := boxOverlap_le_K3 hL hc hd hK he
      have hi := P.disjoint_inner hdis x
      have hh : 0 ≤ (K3 D c d-W e f)*I e f := mul_nonneg (sub_nonneg.mpr hw) hi
      linarith [hn e f,hn f e]
    · have hw : W e f=K3 D c d := boxOverlap_touch hL h3 hc hd he h h' hdis
      rw [hw]; linarith [hn e f,hn f e]
  have hpen : (∑ e,∑ f, pen e f) = δ * ∑ e,N e := by
    simp only [pen,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [← Finset.mul_sum,Finset.sum_add_distrib,nextEdge.sum_comp N]; ring
  have hpen' : (∑ e,∑ f, pen f e) = δ * ∑ e,N e := by rw [Finset.sum_comm]; exact hpen
  have ht := Finset.sum_le_sum (s := Finset.univ) fun e _ =>
    Finset.sum_le_sum (s := Finset.univ) fun f _ => pointwise e f
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at ht
  rw [hpen,hpen'] at ht
  simp_rw [← Finset.mul_sum] at ht
  rw [P.weighted_norm_sum,P.global_norm_sum]
  change (∑ e,∑ f,W e f*I e f) ≤ _ + _*(∑ e,N e)
  dsimp only [δ] at ht
  linarith

/-- The weighted Knabe criterion for each positive global eigenvalue. A local
gap lower bound common to all translates suffices. -/
theorem weighted_knabe [FiniteDimensional ℝ E] {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hL : 2*ℓ < L) (h3 : 3 ≤ L) {c : Fin ℓ → ℝ} {d : Fin (ℓ+1) → ℝ}
    (hc : PosSymmUnimodal ℓ c) (hd : PosSymmUnimodal (ℓ+1) d)
    (hK : max (K1 D c d) (K2 D c d) ≤ K3 D c d)
    {γ μ : ℝ} (hγ : 0 < γ) (hg : P.LocalGap ℓ γ) (hμ : 0 < μ)
    {x : E} (hx : x ≠ 0) (heigen : P.hamiltonian x = μ • x) :
    gapPrefactor D c d * (γ-gapThreshold D c d) ≤ μ := by
  have h := (P.local_weighted_bound (by omega) hℓ hγ hg c d x).trans
    (P.global_weighted_bound hL h3 hc.toSymmUnimodal hd.toSymmUnimodal hK x)
  rw [← P.global_energy,heigen,real_inner_smul_right,real_inner_self_eq_norm_sq,
    norm_smul,Real.norm_eq_abs,abs_of_pos hμ] at h
  have hx' : 0 < μ*‖x‖^2 := mul_pos hμ (sq_pos_of_pos (norm_pos_iff.mpr hx))
  have hs : (γ*K4 D c d-(K0 D c d+K3 D c d-2*K1 D c d)) * (μ*‖x‖^2) ≤
      (K3 D c d * μ) * (μ*‖x‖^2) := by linarith only [h]
  have hscalar := (mul_le_mul_iff_left₀ hx').mp hs
  have hp : 0 < P_cd c d := Finset.sum_pos (fun i _ => mul_pos (hc.pos i) (hd.pos _))
    ⟨⟨0,hℓ⟩,mem_univ _⟩
  have hqd := Q_pos_of_pos (Nat.succ_pos ℓ) hd.pos
  have hsc := S_pos_of_pos hℓ hc.pos
  have hsd := S_pos_of_pos (Nat.succ_pos ℓ) hd.pos
  have hk3 : 0 < K3 D c d := by unfold K3; positivity
  have hk4 : 0 < K4 D c d := by unfold K4; positivity
  unfold gapPrefactor gapThreshold
  rw [div_mul_eq_mul_div,div_le_iff₀ hk3]
  field_simp [hk4.ne']
  nlinarith [mul_nonneg hk4.le (sub_nonneg.mpr hscalar)]

/-- For a frustration-free Hamiltonian the ground energy is zero and the
same estimate holds for the spectral gap, i.e. the least positive eigenvalue. -/
theorem frustration_free_weighted_knabe [FiniteDimensional ℝ E] {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hL : 2*ℓ < L) (h3 : 3 ≤ L) {c : Fin ℓ → ℝ} {d : Fin (ℓ+1) → ℝ}
    (hc : PosSymmUnimodal ℓ c) (hd : PosSymmUnimodal (ℓ+1) d)
    (hK : max (K1 D c d) (K2 D c d) ≤ K3 D c d)
    {γ : ℝ} (hγ : 0 < γ) (hg : P.LocalGap ℓ γ) (hff : P.FrustrationFree) :
    (∃ x : E, x ≠ 0 ∧ P.hamiltonian x = 0) ∧
      ∀ μ : ℝ, 0 < μ → (∃ x : E, x ≠ 0 ∧ P.hamiltonian x=μ • x) →
        gapPrefactor D c d*(γ-gapThreshold D c d) ≤ μ := by
  obtain ⟨x,hx,h⟩ := hff
  refine ⟨⟨x,hx,by simp [P.hamiltonian_apply,h]⟩,?_⟩
  rintro μ hμ ⟨y,hy,he⟩
  exact P.weighted_knabe hℓ hL h3 hc hd hK hγ hg hμ hy he

end SpinProjectors

/-- Complex-linear Hermitian edge projections acting on the underlying real
Hilbert space. Restriction of scalars preserves the Hamiltonian and the norms. -/
def SpinProjectors.ofComplex {D L : ℕ} [NeZero L] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (T : TorusEdge D L → V →ₗ[ℂ] V)
    (hself : ∀ e, (T e).IsSymmetric) (hid : ∀ e x, T e (T e x)=T e x)
    (hcomm : ∀ e f, EdgesDisjoint e f → ∀ x, T e (T f x)=T f (T e x)) :
    letI := InnerProductSpace.rclikeToReal ℂ V
    SpinProjectors D L V := by
  letI := InnerProductSpace.rclikeToReal ℂ V
  letI := IsScalarTower.restrictScalars ℝ ℂ V
  exact ⟨fun e => (T e).restrictScalars ℝ, fun e => (hself e).restrictScalars, hid, hcomm⟩

end
end SpectralGapDiscovery
