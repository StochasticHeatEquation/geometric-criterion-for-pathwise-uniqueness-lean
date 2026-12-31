import OddBalance
import Unified.DotTakeover.Halfline.HalflineMarginalCanonical
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Takeover SHEClosed.Actual.Takeover.Halfline SHEClosed.Actual.Takeover.Unsmoothed
open SHEClosed.Actual.Limit SHEClosed.Actual.Driven SHEClosed.Actual.Slice
open SheTheorem Unified.Stable SHEClosed.Actual.PathSpace
open SHEClosed.Actual.Tight
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace SHEClosed.Actual.Takeover.Halfline.Marginal.MP
attribute [local instance] measure_borel measure_countable
variable {α : Unified.Stable.Index} {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ}
    (σ : FiniteMeasure ℝ) (hn : 2 ≤ n) {γ : ℝ} {H : Set ℝ} {d : ℝ} {t : ℝ≥0}

open CriticalGeometry
open ProbabilityTheory
def price (σ : FiniteMeasure ℝ) (s k x y : ℝ) :=
  4 * (2:ℝ)^k * Real.exp (-(|x-y|^2)/(2048*s)) * s^(-k) * HeatStart.evolve σ (256*s) x

def cut (x y : ℝ) : Set ℝ :=
  if x < y then Iio ((x+y)/2) else Ioi ((x+y)/2)

theorem side_cut (x y : ℝ) :
    cut x y = Ioi ((x+y)/2) ∨ cut x y = Iio ((x+y)/2) := by
  unfold cut
  split <;> simp

theorem cut_disjoint {x y : ℝ} (h : x ≠ y) : Disjoint (cut x y) (cut y x) := by
  apply disjoint_left.mpr
  intro z
  rcases lt_or_gt_of_ne h with p|p
  · simp only [cut, ite_eq_left p, ite_eq_right (not_lt.mpr p.le), mem_Iio, mem_Ioi]
    intro h₁ h₂
    linarith
  · simp only [cut, ite_eq_right (not_lt.mpr p.le), ite_eq_left p, mem_Iio, mem_Ioi]
    intro h₁ h₂
    linarith

def testAt (r x z : ℝ) := heatKernel (128*r) (x-z)
def lossTV (Q : Measure Ξ) (U V : Ξ → FiniteMeasure ℝ) (r x : ℝ) :=
  ∫ ξ, ∫ z, testAt r x z ∂((U ξ : Measure ℝ).toSignedMeasure -
    (V ξ : Measure ℝ).toSignedMeasure).totalVariation ∂Q

def reflected (σ : FiniteMeasure ℝ) (t : ℝ≥0) (r x y : ℝ) :=
  ∫ z, Pkilled (cut x y) ((x+y)/2) t ((cut x y).indicator (testAt r x)) z
    ∂restrictStart σ (cut x y)

-- Remaining deterministic interface only. The initial measure may charge the cut.
structure HeatBridge (σ : FiniteMeasure ℝ) (t : ℝ≥0) (s r x y : ℝ) : Prop where
  free : (∫ z, Pfree t (testAt r x) z ∂σ) = HeatStart.evolve σ (s+127*r) x
  odd : oddMean σ (s+127*r) x y ≤ reflected σ t r x y

open Group15V2.Halfline

theorem bridge {s r : ℝ} (hr : 0 < r) (hu : r < s) (htime : (t : ℝ) = s-r)
    {x y : ℝ} (hne : x ≠ y) : HeatBridge σ t s r x y := by
  classical
  have ht : 0 < (t:ℝ) := by linarith
  have hp : 0 < 128*r := by positivity
  have ha : 128*r+(t:ℝ) = s+127*r := by linarith
  have hs : 0 < s+127*r := by linarith
  let H := cut x y
  let d := (x+y)/2
  have side : H = Ioi d ∨ H = Iio d := side_cut x y
  have mh := (open_side side).measurableSet
  let f := testAt r x
  have mf : Measurable f :=
    ((continuous_heatKernel hp).comp (continuous_const.sub continuous_id)).measurable
  let K := fun z w => killed H d t w z * H.indicator f w
  have mk : Measurable (fun p : ℝ × ℝ => K p.1 p.2) :=
    (km mh d (u:=fun _ : ℝ × ℝ => (t:ℝ)) (x:=Prod.snd) (y:=Prod.fst)
      measurable_const measurable_snd measurable_fst).mul ((mf.indicator mh).comp measurable_snd)
  let A := fun z w => f w * heatKernel t (w-z)
  have ia (z : ℝ) : Integrable (A z) := integrable_heatKernel_mul_heatKernel hp ht x z
  have ea (z : ℝ) : (∫ w, A z w) = heatKernel (s+127*r) (x-z) := by
    rw [← ha]
    exact integral_heatKernel_mul_heatKernel hp ht x z
  have kb (z w : ℝ) : K z w ∈ Icc 0 (A z w) := by
    have b := killed_bounds side ht w z
    have pf : 0 ≤ f w := heatKernel_nonneg _ _
    unfold K A
    rw [mul_comm (f w)]
    by_cases p : w ∈ H
    · rw [indicator_of_mem p]
      exact ⟨mul_nonneg b.1 pf,mul_le_mul_of_nonneg_right b.2 pf⟩
    rw [indicator_of_notMem p, mul_zero]
    exact ⟨le_rfl,mul_nonneg (heatKernel_nonneg _ _) pf⟩
  have ik (z : ℝ) : Integrable (K z) :=
    (ia z).mono' (mk.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (kb z w).1]; exact (kb z w).2)
  let B := fun z => ∫ w, K z w
  have bp (z : ℝ) : 0 ≤ B z := integral_nonneg fun w => (kb z w).1
  have ib : Integrable B (σ : Measure ℝ) :=
    (HeatStart.slice_integrable σ hs x).mono'
      mk.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (bp z), ← ea]
        exact integral_mono (ik z) (ia z) (fun w => (kb z w).2))
  constructor
  · unfold HeatStart.evolve
    apply integral_congr_ae
    filter_upwards with z
    rw [← ea]
    exact integral_congr_ae (ae_of_all _ fun w => mul_comm _ _)
  change (∫ z, oddValue (s+127*r) x y z ∂(σ : Measure ℝ)) ≤ ∫ z in H, B z ∂(σ : Measure ℝ)
  rw [← integral_indicator mh]
  have io : Integrable (oddValue (s+127*r) x y) (σ : Measure ℝ) :=
    ((HeatStart.slice_integrable σ hs x).sub (HeatStart.slice_integrable σ hs y)).sup
      (integrable_const 0)
  refine integral_mono io (ib.indicator mh) fun z => ?_
  unfold oddValue
  by_cases pz : z ∈ H
  · rw [indicator_of_mem pz]
    refine max_le ?_ (bp z)
    rw [← ea, show heatKernel (s+127*r) (y-z) = ∫ w, A (2*d-z) w by
      rw [ea, show x-(2*d-z) = -(y-z) by dsimp [d]; ring, heatKernel_neg]]
    rw [← integral_sub (ia z) (ia _)]
    refine integral_mono ((ia z).sub (ia _)) (ik z) fun w => ?_
    change f w * heatKernel t (w-z) - f w * heatKernel t (w-(2*d-z)) ≤ K z w
    rw [← mul_sub, show w-(2*d-z) = -(2*d-w-z) by ring, heatKernel_neg]
    by_cases pw : w ∈ H
    · simp [K,killed,pw,pz,mul_comm]
    have sign : (2*d-w-z)^2 ≤ (w-z)^2 := by
      rcases side with q|q
      · rw [q,mem_Ioi] at pw pz
        nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_gt pw)) (sub_nonneg.mpr pz.le)]
      · rw [q,mem_Iio] at pw pz
        nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_gt pw)) (sub_nonneg.mpr pz.le)]
    exact (mul_nonpos_of_nonneg_of_nonpos (heatKernel_nonneg _ _)
      (sub_nonpos.mpr (CriticalGeometry.heatRadial sign))).trans (kb z w).1
  rw [indicator_of_notMem pz]
  have sign : (y-z)^2 ≤ (x-z)^2 := by
    rcases lt_or_gt_of_ne hne with h|h
    · simp only [H,cut,ite_eq_left h,mem_Iio,not_lt] at pz
      nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr pz)]
    · simp only [H,cut,ite_eq_right (not_lt.mpr h.le),mem_Ioi,not_lt] at pz
      nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr pz)]
  exact max_le (sub_nonpos.mpr (CriticalGeometry.heatRadial sign)) le_rfl

theorem closePrice {s r x y k L : ℝ} (hs : 0 < s) (hr : s/2 ≤ r) (hu : r < s)
    (hk : 0 ≤ k) (hb : HeatBridge σ t s r x y)
    (hl : L ≤ 2 * ((∫ z, Pfree t (testAt r x) z ∂σ) - reflected σ t r x y)) :
    r^(-k) * L ≤ price σ s k x y := by
  rw [hb.free] at hl
  have hp : 0 < r := by linarith
  have a := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ r^(-k))
  have b := mul_le_mul_of_nonneg_left hb.odd (by positivity : 0 ≤ r^(-k))
  have p := oddScale σ hs ⟨hr,hu.le⟩ hk x y
  rw [focus, rawZoomMean σ k x hs (by norm_num), mul_comm s (256:ℝ)] at p
  refine le_trans ?_ (p.trans_eq ?_)
  · linarith
  · unfold price
    rw [show -(1/2048 * (|x-y|^2/s)) = -(|x-y|^2)/(2048*s) by
      field_simp]
    ring

-- On the product of two independent entire input arrays the two replicas
-- are projections. Only the common array needs recombination.
theorem replica_product {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    [IsProbabilityMeasure μ] (R : Z → FiniteMeasure ℝ) (m : Measurable R) :
    (μ.prod μ).map (fun z => (R z.1,R z.2)) = (μ.map R).prod (μ.map R) := by
  exact (Measure.map_prod_map μ μ m m).symm

-- Z is the complete selected array. L and R are complementary restrictions,
-- J adds the two restricted arrays. Use L on the open x-side and R on its
-- complement, which assigns the cut once even with an atom on the cut.
theorem spliceLaw {Z X Y B : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace B]
    (μ : Measure Z) [IsProbabilityMeasure μ]
    {L : Z → X} {R : Z → Y} {J : X × Y → Z} {T : Z → B}
    (ml : Measurable L) (mr : Measurable R) (mj : Measurable J) (mt : Measurable T)
    (ind : μ.map (fun z => (L z,R z)) = (μ.map L).prod (μ.map R))
    (join : ∀ z, J (L z,R z) = z) :
    (μ.prod μ).map (fun z => T (J (L z.1,R z.2))) = μ.map T := by
  have mp : Measurable (fun z : Z × Z => (L z.1,R z.2)) :=
    (ml.comp measurable_fst).prodMk (mr.comp measurable_snd)
  have h : (μ.prod μ).map (fun z => (L z.1,R z.2)) = μ.map (fun z => (L z,R z)) := by
    rw [ind]
    exact (Measure.map_prod_map μ μ ml mr).symm
  change (μ.prod μ).map ((T ∘ J) ∘ (fun z => (L z.1,R z.2))) = μ.map T
  rw [← Measure.map_map (mt.comp mj) mp, h, Measure.map_map (mt.comp mj) (ml.prodMk mr)]
  simp only [Function.comp_def, join]

theorem shareRestriction {Z X Y : Type*} (L : Z → X) (R : Z → Y)
    (J : X × Y → Z) (l : ∀ a b, L (J (L a,R b)) = L a)
    (r : ∀ a b, R (J (L a,R b)) = R b) (z : Z × Z) :
    L (J (L z.1,R z.2)) = L z.1 ∧ R (J (L z.1,R z.2)) = R z.2 :=
  ⟨l _ _,r _ _⟩

abbrev Arr := Measure Point
abbrev Terminal := FiniteMeasure ℝ
abbrev Sample := Arr × Arr
def part (S : Set Point) (a : Arr) := a.restrict S
def mix (S : Set Point) (z : Sample) := part S z.1 + part Sᶜ z.2

theorem couple {x y : ℝ} (hne : x ≠ y)
    (μ : Measure Arr) [IsProbabilityMeasure μ] (R : Arr → Terminal) (mr : Measurable R)
    (ind : let S := spatialSide (cut x y)
           μ.map (fun a => (part S a,part Sᶜ a)) = (μ.map (part S)).prod (μ.map (part Sᶜ))) :
    let S := spatialSide (cut x y)
    let Q := μ.prod μ
    let J := μ.map (fun a => (R a,a))
    Measurable (mix S) ∧
    Q.map (fun z => (R (mix S z),mix S z)) = J ∧
    Q.map (fun z => (R z.1,z.1)) = J ∧
    Q.map (fun z => (R z.2,z.2)) = J ∧
    Q.map (fun z => (R z.1,R z.2)) =
      (Q.map (fun z => R z.1)).prod (Q.map (fun z => R z.2)) ∧
    (∀ z, (mix S z).restrict S = z.1.restrict S) ∧
    (∀ z, (mix S z).restrict (spatialSide (cut y x)) = z.2.restrict (spatialSide (cut y x))) := by
  let S := spatialSide (cut x y)
  let T := spatialSide (cut y x)
  have ms : MeasurableSet S := spatialSide_meas (open_side (side_cut x y)).measurableSet
  have mt : MeasurableSet T := spatialSide_meas (open_side (side_cut y x)).measurableSet
  have ds : Disjoint T S := disjoint_left.mpr fun z hz h => disjoint_left.mp (cut_disjoint hne) h hz
  have ml : Measurable (part S) := rmeas ms
  have md : Measurable (part Sᶜ) := rmeas ms.compl
  have ma : Measurable (fun p : Sample => p.1 + p.2) := by
    apply Measure.measurable_of_measurable_coe
    intro B mb
    simp only [add_apply]
    exact ((Measure.measurable_coe mb).comp measurable_fst).add
      ((Measure.measurable_coe mb).comp measurable_snd)
  have mf : (μ.prod μ).map Prod.fst = μ := by simp
  have mg : (μ.prod μ).map Prod.snd = μ := by simp
  have mj : Measurable (fun a => (R a,a)) := mr.prodMk measurable_id
  refine ⟨ma.comp ((ml.comp measurable_fst).prodMk (md.comp measurable_snd)),
    spliceLaw μ ml md ma mj ind (fun a => Measure.restrict_add_restrict_compl ms), ?_, ?_, ?_, ?_, ?_⟩
  · exact (Measure.map_map mj measurable_fst).symm.trans (by rw [mf])
  · exact (Measure.map_map mj measurable_snd).symm.trans (by rw [mg])
  · have l : (μ.prod μ).map (fun z => R z.1) = μ.map R :=
      (Measure.map_map mr measurable_fst).symm.trans (by rw [mf])
    have r : (μ.prod μ).map (fun z => R z.2) = μ.map R :=
      (Measure.map_map mr measurable_snd).symm.trans (by rw [mg])
    rw [l,r]
    exact replica_product μ R mr
  · intro z
    change (mix S z).restrict S = _
    rw [mix,part,part,Measure.restrict_add,Measure.restrict_restrict ms,
      Measure.restrict_restrict ms,inter_self,inter_compl_self,Measure.restrict_empty,add_zero]
  · intro z
    change (mix S z).restrict T = z.2.restrict T
    rw [mix,part,part,Measure.restrict_add,Measure.restrict_restrict mt,
      Measure.restrict_restrict mt,disjoint_iff_inter_eq_empty.mp ds,
      inter_eq_self_of_subset_left (show T ⊆ Sᶜ from fun _ hz => disjoint_left.mp ds hz),Measure.restrict_empty,zero_add]

theorem midpoint_stable (hg : 1/(α.val:ℝ) ≤ γ) (hg' : γ < 1) 
    {s r x y k : ℝ} (hs : 0 < s) (hr : s/2 ≤ r) (hupp : r < s)
    (htime : (t : ℝ) = s-r) (hne : x ≠ y) (hk : 0 ≤ k)
    {U V W : Paths.Process Ξ} {A A' A'' : Ξ → Measure Point}
    (mu : Measurable (U t)) (mv : Measurable (V t)) (mw : Measurable (W t))
    (ma : Measurable A) (ma' : Measurable A') (ma'' : Measurable A'')
    (hu : Q.map (fun ξ => (U t ξ,A ξ)) = (sourceLaw α).map (fun ω => (
      rawPath (madeDriver α) (truncated α (by omega : 0 < n)) σ (Scheme.power (α:=α.val)) (by omega) (stable_range α hg hg') t ω,
      Driven.observed (madeDriver α) (truncated α (by omega : 0 < n)) ω)))
    (hv : Q.map (fun ξ => (V t ξ,A' ξ)) = (sourceLaw α).map (fun ω => (
      rawPath (madeDriver α) (truncated α (by omega : 0 < n)) σ (Scheme.power (α:=α.val)) (by omega) (stable_range α hg hg') t ω,
      Driven.observed (madeDriver α) (truncated α (by omega : 0 < n)) ω)))
    (hw : Q.map (fun ξ => (W t ξ,A'' ξ)) = (sourceLaw α).map (fun ω => (
      rawPath (madeDriver α) (truncated α (by omega : 0 < n)) σ (Scheme.power (α:=α.val)) (by omega) (stable_range α hg hg') t ω,
      Driven.observed (madeDriver α) (truncated α (by omega : 0 < n)) ω)))
    (cx : ∀ᵐ ξ ∂Q, (A ξ).restrict (spatialSide (cut x y)) = (A' ξ).restrict (spatialSide (cut x y)))
    (cy : ∀ᵐ ξ ∂Q, (A ξ).restrict (spatialSide (cut y x)) = (A'' ξ).restrict (spatialSide (cut y x)))
    (pair : Q.map (fun ξ => (V t ξ,W t ξ)) = (Q.map (V t)).prod (Q.map (W t))) :
    Q.map (fun ξ => (V t ξ,W t ξ)) = (Q.map (V t)).prod (Q.map (W t)) ∧
    r^(-k) * lossTV Q (U t) (V t) r x ≤ price σ s k x y ∧
    r^(-k) * lossTV Q (U t) (W t) r y ≤ price σ s k y x := by
  have bx := bridge σ (by linarith : 0 < r) hupp htime hne
  have by' := bridge σ (by linarith : 0 < r) hupp htime hne.symm
  have ht : 0 < t := by
    change (0:ℝ) < (t:ℝ)
    linarith
  have hp : 0 < 128*r := by linarith
  have mg (i : ℝ) : Measurable (testAt r i) :=
    ((continuous_heatKernel hp).comp (continuous_const.sub continuous_id)).measurable
  refine ⟨pair, closePrice σ hs hr hupp hk bx ?_, closePrice σ hs hr hupp hk by' ?_⟩
  · exact halfline_mark_loss_stable_canonical σ hn (side_cut x y) hg hg' ht
      mu mv ma ma' hu hv cx (mg x) (fun _ => heatKernel_nonneg _ _) (fun _ => heatKernel_le_at_zero hp _)
  · exact halfline_mark_loss_stable_canonical σ hn (side_cut y x) hg hg' ht
      mu mw ma ma'' hu hw cy (mg y) (fun _ => heatKernel_nonneg _ _) (fun _ => heatKernel_le_at_zero hp _)

theorem midpoint_gaussian (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) 
    {s r x y k : ℝ} (hs : 0 < s) (hr : s/2 ≤ r) (hupp : r < s)
    (htime : (t : ℝ) = s-r) (hne : x ≠ y) (hk : 0 ≤ k)
    {U V W : Paths.Process Ξ} {A A' A'' : Ξ → Measure Point}
    (mu : Measurable (U t)) (mv : Measurable (V t)) (mw : Measurable (W t))
    (ma : Measurable A) (ma' : Measurable A') (ma'' : Measurable A'')
    (hu : Q.map (fun ξ => (U t ξ,A ξ)) = (sourceLaw auxiliaryIndex).map (fun ω => (
      rawPath (madeDriver auxiliaryIndex) (atomic auxiliaryIndex (by omega : 0 < n)) σ (Scheme.power (α:=2)) (by omega) (white_range hg hg') t ω,
      Driven.observed (madeDriver auxiliaryIndex) (atomic auxiliaryIndex (by omega : 0 < n)) ω)))
    (hv : Q.map (fun ξ => (V t ξ,A' ξ)) = (sourceLaw auxiliaryIndex).map (fun ω => (
      rawPath (madeDriver auxiliaryIndex) (atomic auxiliaryIndex (by omega : 0 < n)) σ (Scheme.power (α:=2)) (by omega) (white_range hg hg') t ω,
      Driven.observed (madeDriver auxiliaryIndex) (atomic auxiliaryIndex (by omega : 0 < n)) ω)))
    (hw : Q.map (fun ξ => (W t ξ,A'' ξ)) = (sourceLaw auxiliaryIndex).map (fun ω => (
      rawPath (madeDriver auxiliaryIndex) (atomic auxiliaryIndex (by omega : 0 < n)) σ (Scheme.power (α:=2)) (by omega) (white_range hg hg') t ω,
      Driven.observed (madeDriver auxiliaryIndex) (atomic auxiliaryIndex (by omega : 0 < n)) ω)))
    (cx : ∀ᵐ ξ ∂Q, (A ξ).restrict (spatialSide (cut x y)) = (A' ξ).restrict (spatialSide (cut x y)))
    (cy : ∀ᵐ ξ ∂Q, (A ξ).restrict (spatialSide (cut y x)) = (A'' ξ).restrict (spatialSide (cut y x)))
    (pair : Q.map (fun ξ => (V t ξ,W t ξ)) = (Q.map (V t)).prod (Q.map (W t))) :
    Q.map (fun ξ => (V t ξ,W t ξ)) = (Q.map (V t)).prod (Q.map (W t)) ∧
    r^(-k) * lossTV Q (U t) (V t) r x ≤ price σ s k x y ∧
    r^(-k) * lossTV Q (U t) (W t) r y ≤ price σ s k y x := by
  have bx := bridge σ (by linarith : 0 < r) hupp htime hne
  have by' := bridge σ (by linarith : 0 < r) hupp htime hne.symm
  have ht : 0 < t := by
    change (0:ℝ) < (t:ℝ)
    linarith
  have hp : 0 < 128*r := by linarith
  have mg (i : ℝ) : Measurable (testAt r i) :=
    ((continuous_heatKernel hp).comp (continuous_const.sub continuous_id)).measurable
  refine ⟨pair, closePrice σ hs hr hupp hk bx ?_, closePrice σ hs hr hupp hk by' ?_⟩
  · exact halfline_mark_loss_gaussian_canonical σ hn (side_cut x y) hg hg' ht
      mu mv ma ma' hu hv cx (mg x) (fun _ => heatKernel_nonneg _ _) (fun _ => heatKernel_le_at_zero hp _)
  · exact halfline_mark_loss_gaussian_canonical σ hn (side_cut y x) hg hg' ht
      mu mw ma ma'' hu hw cy (mg y) (fun _ => heatKernel_nonneg _ _) (fun _ => heatKernel_le_at_zero hp _)

theorem exists_stable (hg : 1/(α.val:ℝ) ≤ γ) (hg' : γ < 1) 
    {s r x y k : ℝ} (hs : 0 < s) (hr : s/2 ≤ r) (hupp : r < s)
    (htime : (t : ℝ) = s-r) (hne : x ≠ y) (hk : 0 ≤ k)
    (μ : Measure Arr) [IsProbabilityMeasure μ] (R : Arr → Terminal) (mr : Measurable R)
    (ind : let S := spatialSide (cut x y)
           μ.map (fun a => (part S a,part Sᶜ a)) = (μ.map (part S)).prod (μ.map (part Sᶜ)))
    (law : μ.map (fun a => (R a,a)) = (sourceLaw α).map (fun ω => (
      rawPath (madeDriver α) (truncated α (by omega : 0 < n)) σ (Scheme.power (α:=α.val)) (by omega) (stable_range α hg hg') t ω,
      Driven.observed (madeDriver α) (truncated α (by omega : 0 < n)) ω)))
    : ∃ U V W : Sample → Terminal, Measurable U ∧ Measurable V ∧ Measurable W ∧
      (μ.prod μ).map U = μ.map R ∧ (μ.prod μ).map V = μ.map R ∧ (μ.prod μ).map W = μ.map R ∧
      (μ.prod μ).map (fun z => (V z,W z)) = (μ.map R).prod (μ.map R) ∧
      r^(-k) * lossTV (μ.prod μ) U V r x ≤ price σ s k x y ∧
      r^(-k) * lossTV (μ.prod μ) U W r y ≤ price σ s k y x := by
  obtain ⟨mm,h0,h1,h2,pair,cx,cy⟩ := couple hne μ R mr ind
  let S := spatialSide (cut x y)
  have p := midpoint_stable σ hn hg hg' hs hr hupp htime hne hk
    (U:=fun _ z => R (mix S z)) (V:=fun _ z => R z.1) (W:=fun _ z => R z.2)
    (A:=mix S) (A':=Prod.fst) (A'':=Prod.snd)
    (mr.comp mm) (mr.comp measurable_fst) (mr.comp measurable_snd)
    mm measurable_fst measurable_snd (h0.trans law) (h1.trans law) (h2.trans law)
    (ae_of_all _ cx) (ae_of_all _ cy) pair
  have marg (M : Sample → Arr) (m : Measurable M)
      (e : (μ.prod μ).map (fun z => (R (M z),M z)) = μ.map (fun a => (R a,a))) :
      (μ.prod μ).map (fun z => R (M z)) = μ.map R := by
    have q := congrArg (fun ν : Measure (Terminal × Arr) => ν.map Prod.fst) e
    have mj : Measurable (fun a => (R a,a)) := mr.prodMk measurable_id
    have mj' : Measurable (fun z => (R (M z),M z)) := (mr.comp m).prodMk m
    simp only [Measure.map_map measurable_fst mj',
      Measure.map_map measurable_fst mj,Function.comp_def] at q
    exact q
  exact ⟨_,_,_,mr.comp mm,mr.comp measurable_fst,mr.comp measurable_snd,
    marg _ mm h0,marg _ measurable_fst h1,marg _ measurable_snd h2,replica_product μ R mr,p.2⟩

#print axioms exists_stable

theorem exists_gaussian (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1) 
    {s r x y k : ℝ} (hs : 0 < s) (hr : s/2 ≤ r) (hupp : r < s)
    (htime : (t : ℝ) = s-r) (hne : x ≠ y) (hk : 0 ≤ k)
    (μ : Measure Arr) [IsProbabilityMeasure μ] (R : Arr → Terminal) (mr : Measurable R)
    (ind : let S := spatialSide (cut x y)
           μ.map (fun a => (part S a,part Sᶜ a)) = (μ.map (part S)).prod (μ.map (part Sᶜ)))
    (law : μ.map (fun a => (R a,a)) = (sourceLaw auxiliaryIndex).map (fun ω => (
      rawPath (madeDriver auxiliaryIndex) (atomic auxiliaryIndex (by omega : 0 < n)) σ (Scheme.power (α:=2)) (by omega) (white_range hg hg') t ω,
      Driven.observed (madeDriver auxiliaryIndex) (atomic auxiliaryIndex (by omega : 0 < n)) ω)))
    : ∃ U V W : Sample → Terminal, Measurable U ∧ Measurable V ∧ Measurable W ∧
      (μ.prod μ).map U = μ.map R ∧ (μ.prod μ).map V = μ.map R ∧ (μ.prod μ).map W = μ.map R ∧
      (μ.prod μ).map (fun z => (V z,W z)) = (μ.map R).prod (μ.map R) ∧
      r^(-k) * lossTV (μ.prod μ) U V r x ≤ price σ s k x y ∧
      r^(-k) * lossTV (μ.prod μ) U W r y ≤ price σ s k y x := by
  obtain ⟨mm,h0,h1,h2,pair,cx,cy⟩ := couple hne μ R mr ind
  let S := spatialSide (cut x y)
  have p := midpoint_gaussian σ hn hg hg' hs hr hupp htime hne hk
    (U:=fun _ z => R (mix S z)) (V:=fun _ z => R z.1) (W:=fun _ z => R z.2)
    (A:=mix S) (A':=Prod.fst) (A'':=Prod.snd)
    (mr.comp mm) (mr.comp measurable_fst) (mr.comp measurable_snd)
    mm measurable_fst measurable_snd (h0.trans law) (h1.trans law) (h2.trans law)
    (ae_of_all _ cx) (ae_of_all _ cy) pair
  have marg (M : Sample → Arr) (m : Measurable M)
      (e : (μ.prod μ).map (fun z => (R (M z),M z)) = μ.map (fun a => (R a,a))) :
      (μ.prod μ).map (fun z => R (M z)) = μ.map R := by
    have q := congrArg (fun ν : Measure (Terminal × Arr) => ν.map Prod.fst) e
    have mj : Measurable (fun a => (R a,a)) := mr.prodMk measurable_id
    have mj' : Measurable (fun z => (R (M z),M z)) := (mr.comp m).prodMk m
    simp only [Measure.map_map measurable_fst mj',
      Measure.map_map measurable_fst mj,Function.comp_def] at q
    exact q
  exact ⟨_,_,_,mr.comp mm,mr.comp measurable_fst,mr.comp measurable_snd,
    marg _ mm h0,marg _ measurable_fst h1,marg _ measurable_snd h2,replica_product μ R mr,p.2⟩

#print axioms exists_gaussian

end SHEClosed.Actual.Takeover.Halfline.Marginal.MP

#print axioms SHEClosed.Actual.Takeover.Halfline.Marginal.MP.midpoint_stable
#print axioms SHEClosed.Actual.Takeover.Halfline.Marginal.MP.midpoint_gaussian
#print axioms SHEClosed.Actual.Takeover.Halfline.Marginal.MP.spliceLaw
