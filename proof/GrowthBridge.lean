import Unified.DotTakeover.Deficit09
import Unified.DotTakeover.DyadicPrefixes09
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination

/-! The terminal argument of ordered-growth. No hypothesis about M between
mesh times except the mass-change downward crossing estimate. -/
noncomputable section
open MeasureTheory Finset SHEUnified.Group09
namespace SHEUnified.DC30
universe v

def scale (i : ℕ) : ℝ := Real.exp (-(i:ℝ) * Real.log 2)
def start (J i : ℕ) := scale i - scale J
def ell (J : ℕ) (a : ℝ) (M : ℝ → ℝ) (i : ℕ) :=
  Real.log (M (start J i) / scale i ^ a)
def gain (J : ℕ) (K : ℝ) (M : ℝ → ℝ) (i : ℕ) :=
  min K (Real.log (M (start J (i-1)) / M (start J i)))
def rate (p : ℝ) (i : ℕ) := Real.exp (-p * (i:ℝ))
def bound (c B q L : ℝ) :=
  2 * (max 0 (-Real.log c) + 2 * max 0 L + max 0 (-B) + q + 2)

theorem scale_pos (i : ℕ) : 0 < scale i := Real.exp_pos _

theorem scale_eq (i : ℕ) : scale i = ((2:ℝ)^i)⁻¹ := by
  rw [scale, neg_mul, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]

theorem scale_step (i : ℕ) : 2 * scale (i+1) = scale i := by
  rw [scale_eq, scale_eq, pow_succ]
  field_simp

theorem scale_anti : Antitone scale := by
  apply antitone_nat_of_succ_le
  intro i
  linarith [scale_step i, scale_pos (i+1)]

theorem bracket {J : ℕ} {u : ℝ} (hu : u ∈ Set.Icc 0 (1-scale J)) :
    ∃ i ≤ J, start J i ≤ u ∧ scale J + u ≤ 2 * scale i := by
  classical
  have ex : ∃ n : ℕ, scale n ≤ scale J + u := ⟨J, le_add_of_nonneg_right hu.1⟩
  let i := Nat.find ex
  have hi : i ≤ J := Nat.find_min' ex (le_add_of_nonneg_right hu.1)
  have he : scale i ≤ scale J + u := Nat.find_spec ex
  refine ⟨i,hi,by unfold start; linarith,?_⟩
  by_cases hz : i = 0
  · rw [hz, scale_eq 0, pow_zero, inv_one]
    linarith [hu.2]
  have hp : i-1 < i := by omega
  have hn : ¬ scale (i-1) ≤ scale J + u := Nat.find_min ex hp
  have hs := scale_step (i-1)
  rw [Nat.sub_add_cancel (show 1 ≤ i by omega)] at hs
  exact (lt_of_not_ge hn).le.trans hs.ge

theorem gain_step {J i : ℕ} {M : ℝ → ℝ} {a K : ℝ}
    (hi : 1 ≤ i) (hp : 0 < M (start J (i-1))) (hc : 0 < M (start J i)) :
    gain J K M i - a * Real.log 2 ≤ ell J a M (i-1) - ell J a M i := by
  unfold gain ell
  have h₁ := scale_pos (i-1)
  have h₂ := scale_pos i
  rw [Real.log_div hp.ne' hc.ne', Real.log_div hp.ne' (by positivity),
    Real.log_div hc.ne' (by positivity), Real.log_rpow h₁, Real.log_rpow h₂]
  have hs : scale (i-1) = 2 * scale i := by
    simpa [Nat.sub_add_cancel hi] using (scale_step (i-1)).symm
  rw [hs, Real.log_mul (by norm_num) h₂.ne']
  linarith [min_le_right K (Real.log (M (start J (i-1))) - Real.log (M (start J i)))]

theorem cost_count {E : Finset ℕ} {n : ℕ} {K R : ℝ} {W : ℕ → ℝ} (hk : 0 < K)
    (nn : ∀ i ∈ Ioc 0 n, 0 ≤ W i) (heavy : ∀ i ∈ E, K ≤ W i)
    (budget : ∑ i ∈ Ioc 0 n, W i ≤ K * R) : exceptions E n ≤ R := by
  apply le_of_mul_le_mul_left _ hk
  calc
    _ = ∑ _i ∈ E ∩ Ioc 0 n, K := by simp [exceptions, mul_comm]
    _ ≤ ∑ i ∈ E ∩ Ioc 0 n, W i := sum_le_sum fun i hi => heavy i (mem_inter.mp hi).1
    _ ≤ ∑ i ∈ Ioc 0 n, W i :=
      sum_le_sum_of_subset_of_nonneg (inter_subset_right) (fun i hi _ => nn i hi)
    _ ≤ K * R := budget

/-- W is the actual prefix cost P'_i + log(1+B_i(v_i)); T is the actual
truncated log ratio. The gain bound is only used above a common small floor. -/
structure Prefix (J : ℕ) (a p c G B D δ r R : ℝ) (M : ℝ → ℝ) (W μ : ℕ → ℝ) : Prop where
  init : c * scale J ^ a ≤ M 0
  pos : ∀ i ≤ J, 0 < M (start J i)
  upper : ∀ u ∈ Set.Icc 0 (1 - scale J), M u ≤ R
  nn : ∀ i, 1 ≤ i → i ≤ J → 0 ≤ W i
  budget : ∀ n, 1 ≤ n → n ≤ J → ∑ i ∈ Ioc 0 n, W i ≤
    D * (δ * ((n:ℝ)+1+deficit J p (ell J a M)))
  mean : ∀ i, 1 ≤ i → i ≤ J → 0 ≤ μ i
  good : ∀ i, 1 ≤ i → i ≤ J → W i < D → ell J a M i < B →
    r * M 0 ≤ M (start J i) → G ≤ μ i

def NoDip (J : ℕ) (p r : ℝ) (M : ℝ → ℝ) : Prop :=
  ∀ i ≤ J, ∀ u ∈ Set.Icc (start J i) 2, r * rate p i * M (start J i) ≤ M u

theorem prefix_deficit {J : ℕ} {M : ℝ → ℝ} {W μ : ℕ → ℝ}
    {a p c K G B D δ r R L : ℝ}
    (ha : 0 ≤ a) (hp : 0 < p) (hc : 0 < c) (hd : 0 < D) (hδ : 0 < δ)
    (hg : a * Real.log 2 + 1 < G) (hs : (G+2)*δ < min 1 (min (p/2) (1/4)))
    (h : Prefix J a p c G B D δ r R M W μ)
    (floor : ∀ i ≤ J, r * M 0 ≤ M (start J i))
    (err : ∀ n, 1 ≤ n → n ≤ J →
      |∑ i ∈ Ioc 0 n, (gain J K M i - μ i)| ≤ δ*n+L) :
    deficit J p (ell J a M) ≤ bound c B (a * Real.log 2) L := by
  classical
  let E := (Ioc 0 J).filter fun i => D ≤ W i
  have hq := mul_nonneg ha (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  refine bounded_prefix_deficit (C₀ := -Real.log c) (B := B) hp hq hg hδ hs
    J E (ell J a M) (gain J K M) μ ?_ h.mean ?_ ?_ ?_ err
  · rw [neg_neg, ell, start, sub_self]
    exact Real.log_le_log hc ((le_div_iff₀ (Real.rpow_pos_of_pos (scale_pos J) a)).mpr h.init)
  · intro i hi hij
    exact gain_step hi (h.pos _ (by omega)) (h.pos _ hij)
  · intro i hi hij hne hb
    exact h.good i hi hij (lt_of_not_ge fun he =>
      hne (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hi,hij⟩,he⟩)) hb (floor i hij)
  · intro n hn hnj
    exact cost_count hd (fun i hi =>
      h.nn i (mem_Ioc.mp hi).1 ((mem_Ioc.mp hi).2.trans hnj))
      (fun _ hi => (mem_filter.mp hi).2) (h.budget n hn hnj)

/-- The initial floor is an extra event at time zero. The i=J dyadic dip
estimate by itself gives only r exp(-p J) and cannot replace this event. -/
theorem growth_on_event {J : ℕ} {M : ℝ → ℝ} {a p H r U C : ℝ}
    (hH : 0 ≤ H) (hp : 2*p = (H-a) * Real.log 2) (hr : 0 < r) (hc : 0 < C)
    (hratio : 2 ^ H / (r * Real.exp (-U)) ≤ C)
    (hpos : ∀ i ≤ J, 0 < M (start J i)) (hd : deficit J p (ell J a M) ≤ U)
    (hn : NoDip J p r M) {u : ℝ} (hu : u ∈ Set.Icc 0 (1-scale J)) :
    C⁻¹ * (scale J + u)^H ≤ M u := by
  obtain ⟨i,hi,hstart,hend⟩ := bracket hu
  have hs := scale_pos i
  have hz := hpos i hi
  have hb := (le_max_right _ _).trans ((deficit_ge p (ell J a M) hi).trans hd)
  have hlo : Real.exp (-U - p*i) * scale i ^ a ≤ M (start J i) := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hs a)).mp
    rw [← Real.exp_log (div_pos hz (Real.rpow_pos_of_pos hs a)), Real.exp_le_exp]
    unfold ell at hb
    linarith
  have hneg : r * Real.exp (-U) * scale i ^ H ≤ M u := by
    have hsmall : u ≤ 2 := by linarith [hu.2, scale_pos J]
    calc
      _ = r * rate p i * (Real.exp (-U - p*i) * scale i ^ a) := by
        rw [rate, Real.rpow_def_of_pos hs H, Real.rpow_def_of_pos hs a,
          mul_assoc r, mul_assoc r, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 2
        rw [scale, Real.log_exp]
        linear_combination (i:ℝ) * hp
      _ ≤ r * rate p i * M (start J i) :=
        mul_le_mul_of_nonneg_left hlo (mul_nonneg hr.le (Real.exp_pos _).le)
      _ ≤ M u := hn i hi u ⟨hstart,hsmall⟩
  apply (inv_mul_le_iff₀ hc).mpr
  calc
    _ ≤ (2 * scale i)^H := Real.rpow_le_rpow (add_nonneg (scale_pos J).le hu.1) hend hH
    _ = 2 ^ H * scale i ^ H := Real.mul_rpow (by norm_num) hs.le
    _ ≤ C * (r * Real.exp (-U)) * scale i ^ H := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (by positivity)).mp hratio) (Real.rpow_nonneg hs.le _)
    _ = C * (r * Real.exp (-U) * scale i ^ H) := mul_assoc _ _ _
    _ ≤ C * M u := mul_le_mul_of_nonneg_left hneg hc.le

theorem sum_rates {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (N : ℕ) :
    ∑ i ∈ range N, r * rate p i ≤ r / (1 - Real.exp (-p)) := by
  have hq : Real.exp (-p) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have he : (∑ i ∈ range N, r * rate p i) * (1 - Real.exp (-p)) =
      r * (1 - rate p N) := by
    induction N with
    | zero => simp [rate]
    | succ n ih =>
      have hstep : rate p (n+1) = rate p n * Real.exp (-p) := by
        simp only [rate, Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add]
      rw [sum_range_succ, add_mul, ih, hstep]
      ring
  apply (le_div_iff₀ (sub_pos.mpr hq)).mpr
  rw [he]
  have h : 0 < rate p N := Real.exp_pos _
  nlinarith

variable {Ω : Type v} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]

def dip (J : ℕ) (p r : ℝ) (M : Ω → ℝ → ℝ) (i : ℕ) : Set Ω :=
  {ω | ∃ u ∈ Set.Icc (start J i) 2, M ω u < r * rate p i * M ω (start J i)}

theorem no_dip_prob {J : ℕ} {p r : ℝ} {M : Ω → ℝ → ℝ}
    (hp : 0 < p) (hr : 0 < r)
    (hd : ∀ i ≤ J, Q.real (dip J p r M i) ≤ r * rate p i) :
    Q.real {ω | NoDip J p r (M ω)}ᶜ ≤ r / (1 - Real.exp (-p)) := by
  refine le_trans (b := Q.real (⋃ i ∈ range (J+1), dip J p r M i)) (measureReal_mono ?_ (measure_ne_top _ _)) ?_
  · intro ω hw
    by_contra hf
    apply hw
    intro i hi u hu
    exact le_of_not_gt fun h => hf (Set.mem_iUnion.mpr
      ⟨i, Set.mem_iUnion.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi), u, hu, h⟩⟩)
  · exact (measureReal_biUnion_finset_le _ _).trans
      ((sum_le_sum fun i hi => hd i (Nat.le_of_lt_succ (mem_range.mp hi))).trans
        (sum_rates hp hr _))

/-- C is chosen before the sample space, the mesh and all three processes.
The three probability inputs are a bias/gain event, an interval second moment
for the reverse martingale differences, and ordinary mass-change crossings. -/
theorem ordered_growth_from_prefix {a p c K G B D δ r R H V ε : ℝ}
    (ha : 0 ≤ a) (hH : a < H) (hp : 2*p = (H-a)*Real.log 2)
    (hc : 0 < c) (hd : 0 < D) (hδ : 0 < δ)
    (hg : a * Real.log 2 + 1 < G) (hs : (G+2)*δ < min 1 (min (p/2) (1/4)))
    (hv : 0 ≤ V) (he : 0 < ε)
    (hr : 0 < r) (hsmall : r + r / (1 - Real.exp (-p)) ≤ ε/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {Q : Measure Ω}
      [IsProbabilityMeasure Q] {J : ℕ} {M : Ω → ℝ → ℝ} {W μ : Ω → ℕ → ℝ},
      Q.real {ω | Prefix J a p c G B D δ r R (M ω) (W ω) (μ ω)}ᶜ ≤ ε/4 →
      IntervalL2 Q (fun i ω => gain J K (M ω) i - μ ω i) J V →
      Q.real {ω | ∃ u ∈ Set.Icc (0:ℝ) 2, M ω u < r * M ω 0} ≤ r →
      (∀ i ≤ J, Q.real (dip J p r M i) ≤ r * rate p i) →
      1-ε ≤ Q.real {ω | ∀ u ∈ Set.Icc 0 (1-scale J),
        C⁻¹ * (scale J + u)^H ≤ M ω u ∧ M ω u ≤ C} := by
  have hp' : 0 < p := by
    have : 0 < (H-a)*Real.log 2 := mul_pos (sub_pos.mpr hH) (Real.log_pos (by norm_num))
    linarith
  obtain ⟨L,_,hl⟩ := reverse_prefix_bad.{v} hv hδ (show 0 < ε/4 by positivity)
  let U := bound c B (a * Real.log 2) L
  let C := max R ((2:ℝ) ^ H / (r * Real.exp (-U)))
  have hlo : 2 ^ H / (r * Real.exp (-U)) ≤ C := le_max_right _ _
  have hC : 0 < C := lt_of_lt_of_le (by positivity) hlo
  refine ⟨C,hC,?_⟩
  intro Ω m Q pr J M W μ hbase hvar hzero hdip
  let z := fun i ω => gain J K (M ω) i - μ ω i
  let A := {ω | Prefix J a p c G B D δ r R (M ω) (W ω) (μ ω)}
  let E := {ω | ∀ n : ℕ, 1 ≤ n → n ≤ J → |partialSum z n ω| ≤ δ*n + L}
  let F := {ω | ∃ u ∈ Set.Icc (0:ℝ) 2, M ω u < r * M ω 0}
  let N := {ω | NoDip J p r (M ω)}
  have hE : Q.real Eᶜ ≤ ε/4 := hl hvar
  have hN : Q.real Nᶜ ≤ r / (1 - Real.exp (-p)) := no_dip_prob hp' hr hdip
  apply lower_prob_of_bad
  refine le_trans (b := Q.real ((Aᶜ ∪ Eᶜ) ∪ (F ∪ Nᶜ))) (measureReal_mono ?_) ?_
  · intro ω hw
    by_contra hf
    have hA : Prefix J a p c G B D δ r R (M ω) (W ω) (μ ω) :=
      Classical.byContradiction fun hn => hf (Or.inl (Or.inl hn))
    have hgood : ω ∈ E := Classical.byContradiction fun hn => hf (Or.inl (Or.inr hn))
    have hno : ω ∈ N := Classical.byContradiction fun hn => hf (Or.inr (Or.inr hn))
    have hfloor (i : ℕ) (hi : i ≤ J) : r * M ω 0 ≤ M ω (start J i) := by
      have h0 : scale 0 = 1 := by simp [scale]
      have ht : start J i ∈ Set.Icc (0:ℝ) 2 := by
        unfold start
        exact ⟨sub_nonneg.mpr (scale_anti hi),
          by linarith [scale_anti (Nat.zero_le i), scale_pos J]⟩
      exact le_of_not_gt fun h => hf (Or.inr (Or.inl ⟨_,ht,h⟩))
    have hdef : deficit J p (ell J a (M ω)) ≤ U :=
      prefix_deficit (K := K) ha hp' hc hd hδ hg hs hA hfloor hgood
    apply hw
    intro u hu
    exact ⟨growth_on_event (ha.trans hH.le) hp hr hC hlo hA.pos hdef hno hu,
      (hA.upper u hu).trans (le_max_left _ _)⟩
  · have hp₁ : Q.real (Aᶜ ∪ Eᶜ) ≤ ε/4 + ε/4 :=
      (measureReal_union_le _ _).trans (add_le_add hbase hE)
    have hp₂ : Q.real (F ∪ Nᶜ) ≤ r + r / (1 - Real.exp (-p)) :=
      (measureReal_union_le _ _).trans (add_le_add hzero hN)
    exact (measureReal_union_le _ _).trans
      ((add_le_add hp₁ hp₂).trans (by linarith))

end SHEUnified.DC30
end

#check SHEUnified.DC30.scale_eq
#print axioms SHEUnified.DC30.scale_eq
#check SHEUnified.DC30.bracket
#print axioms SHEUnified.DC30.bracket
#check SHEUnified.DC30.gain_step
#print axioms SHEUnified.DC30.gain_step
#check SHEUnified.DC30.cost_count
#print axioms SHEUnified.DC30.cost_count
#check SHEUnified.DC30.prefix_deficit
#print axioms SHEUnified.DC30.prefix_deficit
#check SHEUnified.DC30.growth_on_event
#print axioms SHEUnified.DC30.growth_on_event
#check SHEUnified.DC30.sum_rates
#print axioms SHEUnified.DC30.sum_rates
#check SHEUnified.DC30.no_dip_prob
#print axioms SHEUnified.DC30.no_dip_prob
#check SHEUnified.DC30.ordered_growth_from_prefix
#print axioms SHEUnified.DC30.ordered_growth_from_prefix
