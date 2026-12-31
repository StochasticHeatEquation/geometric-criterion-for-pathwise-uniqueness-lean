import Unified.DotTakeover.Survival.G19Step
import Unified.DotTakeover.Survival.G19Compact

open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open scoped NNReal ENNReal Topology

noncomputable section
namespace SHEUnified.Group19
universe v

open scoped Pointwise
open Unified.Theory03 Unified.Theory03.Forward
local notation "FM" => FiniteMeasure ℝ

open Unified.Local18
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {s t r R : ℝ}
    {J A : Set ℝ}

variable {d j k C : ℝ} {n : ℕ}

def alive (X : Paths.Process Ω) (J : Set ℝ) (R t k d j C : ℝ) : ℕ → Set Ω
  | 0 => univ
  | n+1 => alive X J R t k d j C n ∩ (stageExit X J R t k d j C n)ᶜ

def laplaceCost (d j C : ℝ) :=
  crossingCost (barrierStart d j C)⁻¹ (stepRatio d) (6*smallFee d)

theorem laplaceCost_pos (hc : 0 < C) (d j : ℝ) : 0 < laplaceCost d j C :=
  crossingCost_pos (inv_pos.mpr (barrier_pos hc d j)) (six_fee d)

theorem alive_past [F.IsComplete P] (h : ReadPaths P F X μ)
    (ht : 0 < t) (ne : J.Nonempty) (w : shortWidth J t) (R k d j C : ℝ) (n : ℕ) :
    MeasurableSet[F (pastTime t n).toNNReal] (alive X J R t k d j C n) := by
  induction n with
  | zero => exact MeasurableSet.univ
  | succ n ih =>
    have inc : pastTime t n ≤ pastTime t (n+1) := by
      rw [pastTime,pastTime,rem_succ]
      linarith [rem_pos ht n]
    exact (F.mono (Real.toNNReal_mono inc) _ ih).inter (exit_meas h ht ne w R k d j C n).compl

theorem first_charge (h : ReadingLaw P F X μ) (ht : 0 < t) (J : Set ℝ) (R : ℝ) :
    (∫ w, amount X J R t 0 w ∂P) = gapPair μ t (enlarge J R t) := by
  have e : remTime t 0 = t := by simp [remTime,stepTime]
  have z : pastTime t 0 = 0 := by rw [pastTime,e,sub_self]
  refine (integral_congr_ae (g:=fun _ => gapPair μ t (enlarge J R t)) ?_).trans (by simp)
  filter_upwards [h.seed t ht (enlarge J R t)] with w hw
  rw [amount_eq,z,Real.toNNReal_zero,stageSet,e]
  exact hw

set_option maxHeartbeats 1500000 in
theorem survival_from_poles [F.IsComplete P] (h : ReadPaths P F X μ)
    (hr : 0 < R) (hd : 0 < d) (hj : 1 ≤ j) (hc : 0 < C)
    (data : ∀ t : ℝ, 0 < t → ∀ J : Set ℝ, J.Nonempty → J.OrdConnected →
      shortWidth J t → ∀ n, SlabInput P F X J R t k d j C n) :
    shortBound P X μ k (laplaceCost d j C) R := by
  intro t ht J ord width
  rcases J.eq_empty_or_nonempty with rfl|ne
  · have em : {w | 0 < (X t.toNNReal w).toMeasure ∅} = ∅ := by ext; simp
    rw [em,measureReal_empty]
    exact mul_nonneg (mul_nonneg (laplaceCost_pos hc d j).le (by positivity)) (charge_nonneg _ _ _)
  let S := alive X J R t k d j C
  let E := stageExit X J R t k d j C
  let M := fun n => ∫ w in S n, amount X J R t n w ∂P
  let Z := fun n => (E n).indicator (fun _ => level t k d j C n)
  let D := (t^(k+1/2) * barrierStart d j C)⁻¹
  have bp := barrier_pos hc d j
  have pq := zero_lt_one.trans (ratio_gt_one hd)
  have pd : 0 < D := by unfold D; positivity
  have ms := alive_past h ht ne width R k d j C
  have me (n) : MeasurableSet (E n) := F.le _ _ (exit_meas h ht ne width R k d j C n)
  have steps : CrossingSteps P (endRead X t J) (gapPair μ t (enlarge J R t))
      D (stepRatio d) (6*smallFee d) := by
    refine ⟨S,rfl,fun n => F.le _ _ (ms n),M,?_,Z,?_,?_,?_,?_,?_,?_⟩
    · unfold M
      rw [show S 0 = univ from rfl, setIntegral_univ]
      exact (first_charge h.1 ht J R).le
    · intro n
      exact ae_of_all _ fun _ => indicator_nonneg (fun _ _ => (level_pos ht hc k d j n).le) _
    · intro n
      exact (integrable_const _).indicator (me _)
    · intro n
      unfold Z
      rw [integral_indicator_const _ (me n),smul_eq_mul]
      exact maximal_past h (rem_pos ht n) (rem_le ht n) (stage_meas ..) (stage_fin ne width R n)
        (level t k d j C n) (ms n)
    · intro n
      filter_upwards [ae_restrict_mem (F.le _ _ (ms n))] with w sw ex
      have en : w ∈ E n := by
        by_contra hn
        exact ex ⟨sw,hn⟩
      unfold Z
      rw [indicator_of_mem en,level,barrier,inv_pow]
      unfold D
      exact le_of_eq (by field_simp)
    · intro n
      exact contraction_past h ht ne width hr hd hj hc (data t ht J ne ord width n) (ms n)
    · intro n
      exact terminal_past h.1 (rem_pos ht n) (rem_le ht n) (stage_meas ..)
        ord.measurableSet (stage_sub ht hr J n) (ms n)
  have out := crossing_survival steps pd (ratio_gt_one hd) (six_fee d)
    (end_meas h.1.ad ord.measurableSet t) (h.1.terminal t ht J ord.measurableSet)
    (fun _ => measureReal_nonneg)
  have eq : {w | 0 < (X t.toNNReal w).toMeasure J} = {w | 0 < endRead X t J w} := by
    ext w
    change 0 < (X t.toNNReal w).toMeasure J ↔ 0 < (X t.toNNReal w).toMeasure.real J
    constructor
    · intro p
      exact ENNReal.toReal_pos p.ne' (measure_ne_top _ _)
    intro p
    exact pos_of_ne_zero fun e => p.ne' (by simp [Measure.real,e])
  rw [eq]
  refine out.trans_eq ?_
  unfold laplaceCost crossingCost D
  rw [Real.rpow_neg ht.le,mul_inv_rev]
  ring

open Unified.Local17.Physical

theorem exponent_data {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    0 < α-α*γ ∧ 1 ≤ α*γ := by
  have p := zero_lt_one.trans ha.1
  exact ⟨sub_pos.mpr (mul_lt_of_lt_one_right p hg.2),(div_le_iff₀' p).mp hg.1⟩

def allSlabs (P : Measure Ω) (F : Filtration ℝ≥0 m) (X : Paths.Process Ω)
    (α γ R C : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ J : Set ℝ, J.Nonempty → J.OrdConnected → shortWidth J t →
    ∀ n, SlabInput P F X J R t (powerIndex α γ) (α-α*γ) (α*γ) C n

theorem power_step [F.IsRightContinuous] [F.IsComplete P]
    {u : Paths.Field Ω} {K : Law} {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2)
    (hg : 1/α ≤ γ ∧ γ < 1) (hr : 4 ≤ R) (hc : 0 < C)
    (sol : Theory15.BoundaryPower P F μ X u K α γ)
    (data : allSlabs P F X α γ R C) :
    let d := α-α*γ
    let j := α*γ
    (0 < barrierStart d j C ∧ 0 < 6*smallFee d ∧ 6*smallFee d < (2:ℝ)^(-1/d)) ∧
    ∀ t : ℝ, 0 < t → ∀ J : Set ℝ, J.Nonempty → J.OrdConnected → shortWidth J t →
      ∀ n, StepConclusion P F X J R t (powerIndex α γ) d j C n := by
  obtain ⟨hd,hj⟩ := exponent_data ha hg
  exact ⟨step_parameters hd hc _, fun t ht J ne ord w n =>
    interval_survival_step (power_paths sol) ht ne ord w (by linarith) hd hj hc
      (data t ht J ne ord w n)⟩

theorem short_increase {D S : ℝ} (h : shortBound P X μ k C R)
    (hc : 0 < C) (cd : C ≤ D) (rs : R ≤ S) : shortBound P X μ k D S := by
  intro t ht J ord width
  have b : 4*R*Real.sqrt t ≤ 4*S*Real.sqrt t :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  have sub : enlarge J R t ⊆ enlarge J S t := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact ⟨x,hx,y,Ioo_subset_Ioo (neg_le_neg b) b hy,rfl⟩
  exact (h t ht J ord width).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right cd (by positivity)) (heat_mono μ ht sub)
      (charge_nonneg _ _ _) (mul_nonneg (hc.le.trans cd) (by positivity)))

/-- Z stays on the coupled basis. The slab input is still needed.
the two first-moment/regularity inputs have been discharged by subtraction. -/
theorem difference_short {i : Option Stable.Index} {γ : ℝ} {ν δ : FM}
    (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) (hr : 4 ≤ R) (hc : 0 < C)
    (w : OrderedWeakPair.{v} i γ ν δ)
    (data : letI := w.m; allSlabs w.P w.F w.Z (orderedAlpha i) γ R C) :
    letI := w.m
    shortBound w.P w.Z δ (powerIndex (orderedAlpha i) γ)
      (laplaceCost (orderedAlpha i-orderedAlpha i*γ) (orderedAlpha i*γ) C) R := by
  letI := w.m
  letI := w.pr
  letI := w.ic
  have ha : 1 < orderedAlpha i ∧ orderedAlpha i ≤ 2 := by
    cases i with
    | none => norm_num [orderedAlpha]
    | some a => exact ⟨a.property.1,a.property.2.le⟩
  obtain ⟨hd,hj⟩ := exponent_data ha hg
  exact survival_from_poles (difference_readings w) (by linarith) hd hj hc data

def shortAndCompact {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) (X : Paths.Process Ω)
    (μ : FM) (k C R : ℝ) : Prop :=
  shortBound P X μ k C R ∧
  ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ L : ℝ,
    P.real {w | 0 < (X t.toNNReal w).toMeasure (Icc (-L) L)} ≤
      compactCost k C R t L * Local18.moment μ 4

theorem both_of_short (h : shortBound P X μ k C R) (hc : 0 < C) (hr : 4 ≤ R) :
    shortAndCompact P X μ k C R :=
  ⟨h,fun _ ht hu L => compact_of_short h hc hr ht hu L⟩

/-- R₀,C₀ are fixed before any basis or pair. The extra clause is local
to the selected coupling. It is not asserted of all ordered marginals. -/
theorem difference_survival {i : Option Stable.Index} {γ : ℝ}
    (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) {R₀ C₀ : ℝ} (hr : 4 ≤ R₀) (hc : 0 < C₀) :
    ∃ D S : ℝ, 0 < D ∧ 4 ≤ S ∧
    (∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω} {K : Law},
      Theory15.BoundaryPower P F μ X u K (orderedAlpha i) γ →
      shortAndCompact P X μ (powerIndex (orderedAlpha i) γ) D S) ∧
    (∀ {ν δ : FM} (w : OrderedWeakPair.{v} i γ ν δ),
      letI := w.m
      allSlabs w.P w.F w.Z (orderedAlpha i) γ R₀ C₀ →
      shortAndCompact w.P w.Z δ (powerIndex (orderedAlpha i) γ) D S) := by
  have ha : 1 < orderedAlpha i ∧ orderedAlpha i ≤ 2 := by
    cases i with
    | none => norm_num [orderedAlpha]
    | some a => exact ⟨a.property.1,a.property.2.le⟩
  obtain ⟨D,S,hd,hs,p⟩ := interval_power_survival.{v} ha hg
  let L := laplaceCost (orderedAlpha i-orderedAlpha i*γ) (orderedAlpha i*γ) C₀
  have pos : 0 < max D L := hd.trans_le (le_max_left _ _)
  have rad : 4 ≤ max S R₀ := hs.trans (le_max_left _ _)
  refine ⟨max D L,max S R₀,pos,rad,?_,?_⟩
  · intro Ω m P pr F rc ic μ X u K sol
    exact both_of_short (short_increase (p sol) hd (le_max_left _ _) (le_max_left _ _)) pos rad
  intro ν δ w
  letI := w.m
  letI := w.pr
  intro input
  exact both_of_short (short_increase (difference_short hg hr hc w input)
    (laplaceCost_pos hc _ _) (le_max_right _ _) (le_max_right _ _)) pos rad

end SHEUnified.Group19
end

#check @SHEUnified.Group19.alive
#print axioms SHEUnified.Group19.alive
#check @SHEUnified.Group19.laplaceCost
#print axioms SHEUnified.Group19.laplaceCost
#check @SHEUnified.Group19.laplaceCost_pos
#print axioms SHEUnified.Group19.laplaceCost_pos
#check @SHEUnified.Group19.alive_past
#print axioms SHEUnified.Group19.alive_past
#check @SHEUnified.Group19.first_charge
#print axioms SHEUnified.Group19.first_charge
#check @SHEUnified.Group19.survival_from_poles
#print axioms SHEUnified.Group19.survival_from_poles
#check @SHEUnified.Group19.exponent_data
#print axioms SHEUnified.Group19.exponent_data
#check @SHEUnified.Group19.allSlabs
#print axioms SHEUnified.Group19.allSlabs
#check @SHEUnified.Group19.power_step
#print axioms SHEUnified.Group19.power_step
#check @SHEUnified.Group19.short_increase
#print axioms SHEUnified.Group19.short_increase
#check @SHEUnified.Group19.difference_short
#print axioms SHEUnified.Group19.difference_short
#check @SHEUnified.Group19.shortAndCompact
#print axioms SHEUnified.Group19.shortAndCompact
#check @SHEUnified.Group19.both_of_short
#print axioms SHEUnified.Group19.both_of_short
#check @SHEUnified.Group19.difference_survival
#print axioms SHEUnified.Group19.difference_survival
#check @Unified.Local18.crossing_survival
#print axioms Unified.Local18.crossing_survival
#check @Unified.Local17.Physical.OrderedWeakPair
#print axioms Unified.Local17.Physical.OrderedWeakPair
