import Unified.DotTakeover.ShapeGaussian
import Unified.DotTakeover.ShapeWeightedCusp
import Unified.Theory09.DensityRate

open MeasureTheory Set Filter Polynomial SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.DotTakeover.ShapeGenerator
open Unified.DotTakeover.ShapeTransform
open Unified.Theory09

/-- Same distributional pair identification for either noise branch. The
inherited proof uses only the left density and finite state measure. -/
theorem stopped_pairs_any {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} {X : Paths.Process Ω} {u : Paths.Field Ω} {α : ℝ} {μ : FiniteMeasure ℝ}
    (H : Paths.PathData P F α μ X u) (σ : Ω → WithTop ℝ≥0) {K : ℝ → ℝ → ℝ} {B : ℝ}
    (hb : boundedKernel K B) :
    (fun p => squarePair K (preState X p)) =ᵐ[stopped P σ] leftSquare u K := by
  filter_upwards [stopped_left H σ] with p hp
  rw [squarePair,integral_prod _ (hb.integrable (preState X p)),← hp]
  unfold weightedMass leftSquare
  apply integral_congr_ae
  filter_upwards with y
  rw [← hp]
  rfl

theorem stopped_offdiag_any {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} {X : Paths.Process Ω} {u : Paths.Field Ω} {α : ℝ} {μ : FiniteMeasure ℝ}
    (H : Paths.PathData P F α μ X u) (σ : Ω → WithTop ℝ≥0) :
    ∀ᵐ p ∂stopped P σ, ∀ᵐ q ∂(preState X p : Measure ℝ).prod (preState X p : Measure ℝ),
      q.1 ≠ q.2 := by
  apply ae_restrict_of_ae
  filter_upwards [H.leftDensity] with p hp
  rw [preState,hp,Paths.densityMeasure]
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (measurable_fst (α := ℝ) (β := ℝ)) measurable_snd).compl).mpr ?_
  filter_upwards with y
  rw [ae_iff]
  rw [show {a : ℝ | ¬ y ≠ a} = {y} by ext a; simp [eq_comm]]
  exact measure_singleton _

theorem stopped_kernel_any {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {α a : ℝ} {μ : FiniteMeasure ℝ}
    (H : Paths.PathData P F α μ X u) (ha : 0 < a) (j : ℝ) (n : ℕ) (T t : ℝ≥0)
    {K : ℝ → ℝ → ℝ} {B : ℝ} (hb : boundedKernel K B) :
    let ν := stopped P (shapeStop X u a j n T t)
    Integrable (fun p => squarePair K (preState X p)) ν ∧
      ∀ᵐ p ∂ν, ‖squarePair K (preState X p)‖ ≤ B*(n:ℝ)^2 := by
  intro ν
  have : IsFiniteMeasure ν := stopped_finite (shapeStop_time H ha j n T t) (t := t) (fun _ => min_le_left ..)
  have hd : ∀ᵐ p ∂ν, ‖squarePair K (preState X p)‖ ≤ B*(n:ℝ)^2 := by
    filter_upwards [stopped_state H ha j n T t] with p hp
    exact (square_bound hb.2 _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (NNReal.coe_nonneg _) hp.1 2) ((abs_nonneg _).trans (hb.2 0 0)))
  exact ⟨Integrable.of_bound ((leftSquare_meas H.predictable hb.1).aestronglyMeasurable.congr
    (stopped_pairs_any H _ hb).symm) _ hd,hd⟩

/-- Off-diagonal dominated convergence with a bounded signed state factor;
branch independent, using the actual common stop. -/
theorem weighted_stopped_kernel_limit {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {α a : ℝ} {μ : FiniteMeasure ℝ}
    (H : Paths.PathData P F α μ X u) (ha : 0 < a) (j : ℝ) (n : ℕ) (T t : ℝ≥0)
    {K : ℝ → ℝ → ℝ} {B : ℝ} {R : ℝ → ℝ → ℝ → ℝ}
    (hb : ∀ η, 0 < η → boundedKernel (R η) B)
    (ht : ∀ y z, y ≠ z → Tendsto (fun η => R η y z) (𝓝[>] (0:ℝ)) (𝓝 (K y z)))
    {A : Ω × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hA : Measurable A)
    (hbound : ∀ᵐ p ∂stopped P (shapeStop X u a j n T t), abs (A p) ≤ M) :
    let ν := stopped P (shapeStop X u a j n T t)
    Tendsto (fun η => ∫ p, A p*squarePair (R η) (preState X p) ∂ν) (𝓝[>] (0:ℝ))
      (𝓝 (∫ p, A p*squarePair K (preState X p) ∂ν)) := by
  intro ν
  have : IsFiniteMeasure ν := stopped_finite (shapeStop_time H ha j n T t) (t := t) (fun _ => min_le_left ..)
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M*(B*(n:ℝ)^2))
    ?_ ?_ (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with η hη
    exact hA.aestronglyMeasurable.mul (stopped_kernel_any H ha j n T t (hb η hη)).1.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with η hη
    filter_upwards [hbound,(stopped_kernel_any H ha j n T t (hb η hη)).2] with p hAp hR
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul hAp hR (norm_nonneg _) hM
  · filter_upwards [stopped_offdiag_any H (shapeStop X u a j n T t)] with p hp
    apply Tendsto.const_mul
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      ?_ ?_ (integrable_const _) (hp.mono fun q hq => ht _ _ hq)
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact (hb η hη).1.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact .of_forall fun _ => (Real.norm_eq_abs _).le.trans ((hb η hη).2 _ _)


theorem weighted_gap_passes {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {α a : ℝ} {μ : FiniteMeasure ℝ}
    (H : Paths.PathData P F α μ X u) (ha : 0 < a) (j : ℝ) (n : ℕ) (T t : ℝ≥0)
    {U : ℝ → ℝ → ℝ} {B : ℝ} (hu : boundedKernel U B)
    {b : ℝ} (hb : b ≠ 0) {G : ℝ → ℝ} {R : ℝ → ℝ → ℝ} {C : ℝ}
    (hm : Measurable G) (hg : ∀ r, abs (G r) ≤ C)
    (hr : ∀ η, 0 < η → Continuous (R η) ∧ ∀ r, abs (R η r) ≤ C)
    (ht : ∀ r, r ≠ 0 → Tendsto (fun η => R η r) (𝓝[>] (0:ℝ)) (𝓝 (G r)))
    {A : Ω × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hA : Measurable A)
    (hbound : ∀ᵐ p ∂stopped P (shapeStop X u a j n T t), abs (A p) ≤ M) :
    passes (stopped P (shapeStop X u a j n T t))
      (fun η p => A p * pairRead X (gapPair U b (R η)) p)
      (fun p => A p * pairRead X (gapPair U b G) p) := by
  have hd (η) (he : 0 < η) := gap_bounded hu b (hr η he).1.measurable (hr η he).2
  have hgap := gap_bounded hu b hm hg
  have hh : ∀ᵐ p ∂stopped P (shapeStop X u a j n T t), ‖A p‖ ≤ M :=
    hbound.mono fun _ hp => (Real.norm_eq_abs _).le.trans hp
  refine ⟨fun η he => (stopped_kernel_any H ha j n T t (hd η he)).1.bdd_mul hA.aestronglyMeasurable hh,
    (stopped_kernel_any H ha j n T t hgap).1.bdd_mul hA.aestronglyMeasurable hh,
    weighted_stopped_kernel_limit H ha j n T t hd ?_ hM hA hbound⟩
  exact fun y z hy => (ht _ (mul_ne_zero hb (sub_ne_zero.mpr hy))).const_mul _

theorem weighted_ordinary_passes {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {α a h : ℝ} {μ : FiniteMeasure ℝ}
    (H : Paths.PathData P F α μ X u) (ha : 0 < a) (j : ℝ) (n : ℕ) (T t : ℝ≥0)
    (hh : 0 < h) (k x : ℝ) {b : ℝ} (hb : b ≠ 0)
    {l : ℝ} (hl : 0 ≤ l) {φ : ℝ → ℝ} (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hn : ∀ y, 0 ≤ φ y) (hi : (∫ y, φ y) = 1)
    {A : Ω × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hA : Measurable A)
    (hbound : ∀ᵐ p ∂stopped P (shapeStop X u a j n T t), abs (A p) ≤ M) :
    let U := ordinary (weight h k x) b l
    passes (stopped P (shapeStop X u a j n T t))
      (fun η p => A p * pairRead X (gapPair U b (smoothCusp l (dilate φ η))) p)
      (fun p => A p * pairRead X (gapPair U b (cuspValue l)) p) := by
  obtain ⟨_,_,_,_,hu,_⟩ := jet_bounds hh k x b l
  refine weighted_gap_passes H ha j n T t hu hb (G := cuspValue l) (C := 1) (by unfold cuspValue; fun_prop)
    ?_ (fun η he => ⟨(smooth_bounds hl hc hk hn hi he).1,
      (smooth_bounds hl hc hk hn hi he).2.2.1⟩) (fun r _ => smooth_limit hc hk hn hi hl r) hM hA hbound
  intro r
  rw [cuspValue,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl) (abs_nonneg _)

theorem weighted_mixed_passes {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {α a h : ℝ} {μ : FiniteMeasure ℝ}
    (H : Paths.PathData P F α μ X u) (ha : 0 < a) (j : ℝ) (n : ℕ) (T t : ℝ≥0)
    (hh : 0 < h) (k x : ℝ) {b : ℝ} (hb : b ≠ 0)
    {l : ℝ} (hl : 0 ≤ l) {φ : ℝ → ℝ} (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hn : ∀ y, 0 ≤ φ y) (hi : (∫ y, φ y) = 1) (hs : ∀ r, 1 ≤ |r| → φ r = 0)
    {A : Ω × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hA : Measurable A)
    (hbound : ∀ᵐ p ∂stopped P (shapeStop X u a j n T t), abs (A p) ≤ M) :
    let U := mixed (weight h k x) b
    passes (stopped P (shapeStop X u a j n T t))
      (fun η p => A p * pairRead X (gapPair U b (slope l (dilate φ η))) p)
      (fun p => A p * pairRead X (gapPair U b (cuspSlope l)) p) := by
  obtain ⟨_,_,_,_,_,hu⟩ := jet_bounds hh k x b l
  have ht (r : ℝ) (hr : r ≠ 0) : Tendsto (fun η => slope l (dilate φ η) r)
      (𝓝[>] (0:ℝ)) (𝓝 (cuspSlope l r)) := by
    refine ((slope_limit hc hk hn hi hs hl r).div_const r).congr' ?_
    exact .of_forall fun η => mul_div_cancel_left₀ _ hr
  refine weighted_gap_passes H ha j n T t hu hb (C := l) (by unfold cuspSlope; fun_prop)
    ?_ (fun η he => ⟨(smooth_bounds hl hc hk hn hi he).2.1,
      (smooth_bounds hl hc hk hn hi he).2.2.2⟩) ht hM hA hbound
  intro r
  by_cases hr : r = 0
  · simpa [cuspSlope,hr] using hl
  apply le_of_tendsto (ht r hr).abs
  filter_upwards [self_mem_nhdsWithin] with η he
  exact (smooth_bounds hl hc hk hn hi he).2.2.2 _

theorem bump_transfer_any {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} {X : Paths.Process Ω} {u : Paths.Field Ω} {α h : ℝ} {μ : FiniteMeasure ℝ}
    (H : Paths.PathData P F α μ X u) (σ : Ω → WithTop ℝ≥0)
    (hh : 0 < h) (k x : ℝ) {d b : ℝ} (hd : 0 < d) (hb : b = d ∨ b = -d)
    {φ : ℝ → ℝ} (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hn : ∀ y, 0 ≤ φ y) (hi : (∫ y, φ y) = 1) {η : ℝ} (hη : 0 < η) :
    let w := weight h k x
    pairRead X (gapPair (weights w) b (dilate φ η)) =ᵐ[stopped P σ]
      fun p => diagonal (mollifierLaw φ) (normalized d x 1 w (leftField u p)) η := by
  intro w
  obtain ⟨h₁,h₂,_,_⟩ := dilate_data hc hk hn hi hη
  obtain ⟨_,hB⟩ := bump_kernel hh k x d h₁ h₂
  filter_upwards [stopped_pairs_any H σ hB] with p hp
  have he : squarePair (gapPair (weights w) b (dilate φ η)) (preState X p) =
      squarePair (gapPair (weights w) d (dilate φ η)) (preState X p) := by
    rcases hb with h'|h' <;> rw [h']
    exact gap_swap ..
  unfold pairRead
  rw [he]
  exact hp.trans ((gap_push u p x hd w _).trans (diag_dilate hc hn hη _))

theorem weighted_bump_passes {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {α a h : ℝ} {μ : FiniteMeasure ℝ}
    (H : Paths.PathData P F α μ X u) (ha : 0 < a) (j : ℝ) (n : ℕ) (T t : ℝ≥0)
    (hh : 0 < h) (k x : ℝ) {d b : ℝ} (hd : 0 < d) (hb : b = d ∨ b = -d)
    {φ : ℝ → ℝ} (hc : Continuous φ) (hk : HasCompactSupport φ) (hn : ∀ y, 0 ≤ φ y) (hi : (∫ y, φ y) = 1)
    {A : Ω × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hA : Measurable A)
    (hbound : ∀ᵐ p ∂stopped P (shapeStop X u a j n T t), abs (A p) ≤ M) :
    let w := weight h k x
    passes (stopped P (shapeStop X u a j n T t))
      (fun η p => A p * pairRead X (gapPair (weights w) b (dilate φ η)) p)
      (fun p => A p * diagonalMass u d x w p) := by
  intro w
  let σ := shapeStop X u a j n T t
  let ν := stopped P σ
  let N := fun p => normalized d x 1 w (leftField u p)
  have hσ : IsStoppingTime F σ := shapeStop_time H ha j n T t
  have hle : σ ≤ energyStop (rootRate u 2) n :=
    fun _ => (min_le_right ..).trans ((min_le_right ..).trans
      ((min_le_right ..).trans (min_le_right ..)))
  obtain ⟨h2,hclock⟩ := stopped_square (P := P) H.predictable hσ hle
  have hu := measurable_leftField H.predictable
  have hw : Measurable w := weight_measurable hh k x
  obtain ⟨_,_,W,_,hW⟩ := weight_jet hh k x
  have hw' : ∀ y, abs (w y) ≤ W := fun y => (hW y).1
  have he (η) (hη : 0 < η) := bump_transfer_any H σ hh k x hd hb hc hk hn hi hη
  have hN : Measurable (Function.uncurry N) := by
    have h' : Measurable (fun p : (Ω × ℝ) × ℝ => leftField u p.1 (x+d⁻¹*p.2)) :=
      hu.comp (measurable_fst.prodMk (measurable_const.add (measurable_const.mul measurable_snd)))
    exact measurable_const.mul ((hw.comp
      (measurable_const.add (measurable_const.mul measurable_snd))).mul h')
  have hD : Integrable (diagonalMass u d x w) ν := by
    refine (hclock.const_mul ((d*1)⁻¹ ^ 2 * W^2 * d)).mono'
      ((hN.pow_const 2).stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable ?_
    filter_upwards [h2] with p hp
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ diagonalMass u d x w p from integral_nonneg fun _ => sq_nonneg _)]
    exact (normalized_energy (x := x) hd zero_lt_one le_rfl hw hw'
      (hu.comp measurable_prodMk_left) hp).2
  have hNorm : ∀ᵐ p ∂ν, MemLp (N p) 2 volume := by
    filter_upwards [h2] with p hp
    exact (normalized_energy (x := x) hd zero_lt_one le_rfl hw hw' (hu.comp measurable_prodMk_left) hp).1
  have hAb : ∀ᵐ p ∂ν, ‖A p‖ ≤ M := hbound.mono fun _ h => (Real.norm_eq_abs _).le.trans h
  let _ := law_prob hc hk hn hi
  refine ⟨?_,hD.bdd_mul hA.aestronglyMeasurable hAb,?_⟩
  · intro η hη
    obtain ⟨h₁,h₂,_,_⟩ := dilate_data hc hk hn hi hη
    obtain ⟨_,hB⟩ := bump_kernel hh k x b h₁ h₂
    exact (stopped_kernel_any H ha j n T t hB).1.bdd_mul hA.aestronglyMeasurable hAb
  · have ht := weighted_stopped_diagonal_limit (mollifierLaw φ) hN hNorm hD hA hM hbound
    refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact integral_congr_ae ((he η hη).mono fun p hp => congrArg (A p * ·) hp.symm)


theorem weighted_signed_slot_pass {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {α a h : ℝ} {μ : FiniteMeasure ℝ}
    (H : Paths.PathData P F α μ X u) (ha : 0 < a) (j : ℝ) (n : ℕ) (T t : ℝ≥0)
    (hh : 0 < h) (k x : ℝ) {d b : ℝ} (hd : 0 < d) (hb : b = d ∨ b = -d)
    {l : ℝ} (hl : 0 ≤ l) {φ : ℝ → ℝ} (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hn : ∀ y, 0 ≤ φ y) (hi : (∫ y, φ y) = 1) (hs : ∀ r, 1 ≤ |r| → φ r = 0)
    {A : Ω × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hA : Measurable A)
    (hbound : ∀ᵐ p ∂stopped P (shapeStop X u a j n T t), abs (A p) ≤ M) :
    let w := weight h k x
    passes (stopped P (shapeStop X u a j n T t))
      (fun η p => A p * preHeat X (gapPair (weights w) b (smoothCusp l (dilate φ η))) p)
      (fun p => A p * slotRate X u h k x b d l p) := by
  intro w
  have hne : b ≠ 0 := by rcases hb with e|e <;> rw [e] <;> linarith
  have ho := weighted_ordinary_passes H ha j n T t hh k x hne hl hc hk hn hi hM hA hbound
  have hm := weighted_mixed_passes H ha j n T t hh k x hne hl hc hk hn hi hs hM hA hbound
  have hD := weighted_bump_passes H ha j n T t hh k x hd hb hc hk hn hi hM hA hbound
  have hP := (((ho.add hm).add (hD.scale (-2*l*b^2))).scale (1/2))
  have he : (fun p : Ω × ℝ => (1/2:ℝ) *
      (A p*pairRead X (gapPair (ordinary w b l) b (cuspValue l)) p +
       A p*pairRead X (gapPair (mixed w b) b (cuspSlope l)) p +
       (-2*l*b^2)*(A p*diagonalMass u d x w p))) =
      (fun p => A p*slotRate X u h k x b d l p) := by
    funext p
    unfold slotRate regularSlot w
    ring
  change passes _ _ (fun p => (1/2:ℝ) *
      (A p*pairRead X (gapPair (ordinary w b l) b (cuspValue l)) p +
       A p*pairRead X (gapPair (mixed w b) b (cuspSlope l)) p +
       (-2*l*b^2)*(A p*diagonalMass u d x w p))) at hP
  rw [he] at hP
  refine hP.replace ?_
  intro η hη p
  rw [preHeat_parts hh k x b hl hc hk hn hi hη X p]
  ring

theorem shapeDiagonal_ae_any {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} {X : Paths.Process Ω} {u : Paths.Field Ω} {α h : ℝ}
    {μ : FiniteMeasure ℝ} (_H : Paths.PathData P F α μ X u) (σ : Ω → WithTop ℝ≥0)
    (k x d : ℝ) (hz : ∀ᵐ p ∂stopped P σ, 0 < weightedMass u (weight h k x) p) :
    diagonalMass u d x (weight h k x) =ᵐ[stopped P σ]
      shapeDiagonal u d x (weight h k x) := by
  filter_upwards [hz] with p hp
  unfold diagonalMass shapeDiagonal
  rw [unnormalize hp.ne',← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ => mul_pow _ _ _)

/-- The exact original signed heat prefactor Bsharp(z)/z times the sum of
the two distributional physical second-derivative slots. Both orientations
pass to the actual original regular heat + diagonal terms, in either branch. -/
theorem original_weighted_heat_pass {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {α a h : ℝ} {μ : FiniteMeasure ℝ}
    (H : Paths.PathData P F α μ X u) (ha : 0 < a) (j : ℝ) (n : ℕ) (hn : 0 < n) (T t : ℝ≥0)
    (hh : a ≤ h) (k x : ℝ) {c : ℝ} (hc' : 0 < c)
    {φ : ℝ → ℝ} (hc : Continuous φ) (hk : HasCompactSupport φ) (hnn : ∀ y, 0 ≤ φ y)
    (hi : (∫ y, φ y) = 1) (hs : ∀ r, 1 ≤ |r| → φ r = 0)
    {x₀ β : ℝ} (hx₀ : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (B : ℝ[X]) :
    let σ := shapeStop X u a j n T t
    let ν := stopped P σ
    let d := Real.sqrt (c/h)
    let l := (119/100:ℝ)
    let w := weight h k x
    let z := weightedMass u w
    let A := fun p => Bsharp x₀ β B (z p)/(z p)
    let K := cuspHeat h k x c l φ
    passes ν (fun η p => A p*(preHeat X (K η) p + preHeat X (transposeK (K η)) p))
      (fun p => A p*(regularHeat X h k x d l p + (-2*l*(c/h))*shapeDiagonal u d x w p)) := by
  intro σ ν d l w z A K
  have hp := ha.trans_le hh
  have hd : 0 < d := Real.sqrt_pos.mpr (div_pos hc' hp)
  have hl : 0 ≤ l := by norm_num [l]
  obtain ⟨δ,U,hδ,hU,hwin⟩ := stopped_window H ha hh j |x| k hn T t
  obtain ⟨_,hB,_,M,hM,hBb⟩ := Bsharp_regular hx₀ hβ B
  have hz := weightedMass_measurable H.predictable (weight_measurable hp k x)
  have hA : Measurable A := (hB.comp hz).div hz
  have hAM : ∀ᵐ p ∂ν, abs (A p) ≤ M/δ := by
    filter_upwards [hwin] with p hp'
    have hzp : δ ≤ z p := (hp' h ⟨hh,le_rfl⟩ x le_rfl).1.1
    have hzpos := hδ.trans_le hzp
    unfold A
    rw [abs_div,abs_of_pos hzpos]
    exact (div_le_div_of_nonneg_right (hBb _ hzpos).1 hzpos.le).trans
      (div_le_div_of_nonneg_left hM hδ hzp)
  have h₁ := weighted_signed_slot_pass H ha j n T t hp k x hd (.inl (rfl : d=d)) hl hc hk hnn hi hs
    (by positivity : 0 ≤ M/δ) hA hAM
  have h₂ := weighted_signed_slot_pass H ha j n T t hp k x hd (.inr (rfl : -d = -d)) hl hc hk hnn hi hs
    (by positivity : 0 ≤ M/δ) hA hAM
  have he : (fun p => A p*slotRate X u h k x d d l p + A p*slotRate X u h k x (-d) d l p) =
      (fun p => A p*(regularHeat X h k x d l p + (-2*l*(c/h))*diagonalMass u d x w p)) := by
    funext p
    rw [← slots_sum X u hp k x hc' l p]
    ring
  have hP := h₁.add h₂
  rw [he] at hP
  have hPP := hP.replace (V := fun η p => A p*(preHeat X (K η) p + preHeat X (transposeK (K η)) p)) ?_
  · have hhD := shapeDiagonal_ae_any H σ k x d (shape_coefficients H ha hh j k x hn T t).1
    have hE : (fun p => A p*(regularHeat X h k x d l p + (-2*l*(c/h))*diagonalMass u d x w p)) =ᵐ[ν]
        fun p => A p*(regularHeat X h k x d l p + (-2*l*(c/h))*shapeDiagonal u d x w p) := by
      filter_upwards [hhD] with p hp'
      dsimp only at *
      rw [hp']
    refine ⟨hPP.1,hPP.2.1.congr hE,?_⟩
    rw [← integral_congr_ae hE]
    exact hPP.2.2
  · intro η hη p
    rw [show K η = gapPair (weights w) d (smoothCusp l (dilate φ η)) from rfl]
    have hT := cusp_transpose h k x c l φ η
    change transposeK (gapPair (weights w) d (smoothCusp l (dilate φ η))) =
       gapPair (weights w) (-d) (smoothCusp l (dilate φ η)) at hT
    rw [hT]
    ring


/-- Three unnormalized physical heat coordinates z, zG, z²C. -/
def coordinateTests (B : ℝ → ℝ) (z L Q : ℝ) : Fin 4 → ℝ :=
  ![z*B z,B z*L,B z*Q/z,∫ w in 0..z, B w]

theorem shapeTests_eq_coordinates (μ : Measure ℝ) (B g : ℝ → ℝ) (K : ℝ → ℝ → ℝ)
    (hz : 0 < mass μ) :
    shapeTests B g K μ = coordinateTests B (mass μ) (lin μ g) (quad μ K) := by
  rw [shapeTests,ite_eq_right hz.ne',normLaw_lin,normLaw_quad]
  funext i
  fin_cases i <;> simp [coordinateTests]
  · field_simp [hz.ne']
  · field_simp [hz.ne']

def heatChain (B D : ℝ → ℝ) (z L Q dz dL dQ : ℝ) : Fin 4 → ℝ :=
  ![(B z+z*D z)*dz,D z*dz*L+B z*dL,(D z/z-B z/z^2)*dz*Q+B z/z*dQ,B z*dz]

/-- Exact first-order chain rule in z,zG,z²C, including arbitrary heat
directions and the primitive, for the original transformed factor. -/
theorem original_heat_chain {x₀ β : ℝ} (hx₀ : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (P : ℝ[X])
    {z : ℝ} (hz : 0 < z) (L Q dz dL dQ : ℝ) (i : Fin 4) :
    let B := Bsharp x₀ β P
    HasDerivAt (fun t => coordinateTests B (z+t*dz) (L+t*dL) (Q+t*dQ) i)
      (heatChain B (deriv B) z L Q dz dL dQ i) 0 := by
  intro B
  obtain ⟨hC,hm,hint,_⟩ := Bsharp_regular hx₀ hβ P
  have hB : HasDerivAt B (deriv B z) z :=
    ((hC.differentiableOn (by norm_num)) _ hz).differentiableAt (Ioi_mem_nhds hz) |>.hasDerivAt
  have hZ : HasDerivAt (fun t : ℝ => z+t*dz) dz 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const dz).const_add z
  have hL : HasDerivAt (fun t : ℝ => L+t*dL) dL 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const dL).const_add L
  have hQ : HasDerivAt (fun t : ℝ => Q+t*dQ) dQ 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const dQ).const_add Q
  have hB₀ : HasDerivAt B (deriv B z) (z+0*dz) := by simpa using hB
  have hBB : HasDerivAt (fun t => B (z+t*dz)) (deriv B z*dz) 0 :=
    hB₀.comp (h := fun t => z+t*dz) 0 hZ
  fin_cases i
  · change HasDerivAt (fun t => (z+t*dz)*B (z+t*dz)) ((B z+z*deriv B z)*dz) 0
    convert hZ.mul hBB using 1
    simp; ring
  · change HasDerivAt (fun t => B (z+t*dz)*(L+t*dL)) (deriv B z*dz*L+B z*dL) 0
    convert hBB.mul hL using 1
    simp
  · change HasDerivAt (fun t => B (z+t*dz)*(Q+t*dQ)/(z+t*dz))
      ((deriv B z/z-B z/z^2)*dz*Q+B z/z*dQ) 0
    convert (hBB.mul hQ).div hZ (by simpa using hz.ne') using 1
    simp only [Pi.mul_apply,zero_mul,add_zero]
    field_simp
    ring
  · change HasDerivAt (fun t => ∫ w in 0..z+t*dz, B w) (B z*dz) 0
    have hP := intervalIntegral.integral_hasDerivAt_right (hint z hz)
      hm.stronglyMeasurable.stronglyMeasurableAtFilter hB.continuousAt
    have hP' : HasDerivAt (fun u => ∫ w in 0..u, B w) (B z) (z+0*dz) := by simpa using hP
    exact hP'.comp (h := fun t => z+t*dz) 0 hZ

#print axioms shapeTests_eq_coordinates
#print axioms original_heat_chain

#print axioms weighted_signed_slot_pass
#print axioms shapeDiagonal_ae_any
#print axioms original_weighted_heat_pass

#print axioms weighted_ordinary_passes
#print axioms weighted_mixed_passes
#print axioms weighted_bump_passes

#print axioms stopped_pairs_any
#print axioms stopped_offdiag_any
#print axioms stopped_kernel_any
#print axioms weighted_stopped_kernel_limit
end Unified.DotTakeover.ShapeGenerator
