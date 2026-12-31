import CutProjection

/- The sole spectral inequality used in constructing the splice is
a one-point square inequality. The provisional law on four outcomes
never enters the transition assumption or the square estimate. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

local notation "FM" => FiniteMeasure ℝ
local notation "Pair" => (FM × FM)
local notation "Quad" => (Pair × Pair)

variable {S Y : Type*} [MeasurableSpace S] [MeasurableSpace Y] {Q : Measure S} {R : Measure FM}
    {A : S → Y} {B : FM → Y} {f : Y → ℝ}

theorem imageMean (ma : Measurable A) (mb : Measurable B) (mf : Measurable f)
    (e : Q.map A = R.map B) :
    (∫ z, f (A z) ∂Q) = ∫ ν, f (B ν) ∂R := by
  rw [← integral_map ma.aemeasurable mf.aestronglyMeasurable,e,
    integral_map mb.aemeasurable mf.aestronglyMeasurable]

theorem imageFinite (ma : Measurable A) (mb : Measurable B) (mf : Measurable f)
    (e : Q.map A = R.map B) (i : Integrable (fun ν => f (B ν)) R) :
    Integrable (fun z => f (A z)) Q := by
  apply (integrable_map_measure mf.aestronglyMeasurable ma.aemeasurable).mp
  rw [e]
  exact (integrable_map_measure mf.aestronglyMeasurable mb.aemeasurable).mpr i

noncomputable def kernelSquare (K : Kernel FM FM) (Φ : FM → ℝ) (k h M : ℝ) : Prop :=
  ∀ μ x, (∫ ν, Φ (focus (h/2) k x ν)^2 ∂K μ) ≤ M * wide 128 (focus h k x μ)^2

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {α T h k M : ℝ} {μ : FM} {Φ : FM → ℝ} {K : Kernel FM FM}

theorem projectedSide (ad : Adapted F X) (mean : backwardHeat P F X)
    (tr : Shift.Transition P F X (h/2).toNNReal K)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (hh : 0 < h) (hs : h ≤ T/2) (hm : 4*2^k ≤ M) (sq : kernelSquare K Φ k h M)
    (x y : ℝ) {U V : Quad → FM} (mu : Measurable U) :
    let t := (T-h).toNNReal
    let f := atZoom Φ X k (h/2) T x
    let g := atZoom wideTest X k (h/2) T x
    ∀ᵐ w ∂P, ∀ Q : Measure Quad, Q.map U = (K (X t w)).map (focus (h/2) k x) →
      priceAt Q U V (sidePrice (X t w) h k x y) →
      P[f | F t] w = (∫ z, Φ (U z) ∂Q) ∧
      spliceRaw Q Φ (initialZoom X k T h x w) U V M (1/2048) (|x-y|^2/h) (P[g | F t] w) := by
  let L := focus (h/2) k x
  have ml : Measurable L := focusMeas _ _ _
  have mw : Measurable wideTest := heatMomentMeas (by norm_num)
  have md : Measurable (fun ν => Φ ν ^ 2) := mΦ.pow_const _
  obtain ⟨i,j⟩ := zoomObservation ad mean mΦ dom hh hs k x
  have d := (memLp_two_iff_integrable_sq j.aestronglyMeasurable).mp j
  have e := cutProjection ad tr hh hs (mΦ.comp ml) (j.integrable (by norm_num))
  have g := cutProjection ad tr hh hs (mw.comp ml) i
  have b := cutProjection ad tr hh hs (md.comp ml) d
  filter_upwards [e,g,b] with w ew gw bw Q eq price
  have s := imageMean mu ml md eq
  have u := imageMean mu ml mw eq
  have si := imageFinite mu ml md eq bw.1
  have ui := imageFinite mu ml mw eq gw.1
  refine ⟨ew.2.trans (imageMean mu ml mΦ eq).symm,si,
    s.trans_le (sq _ _),ui,u.trans gw.2.symm,price.1,price.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le)
    (heatMomentNonneg _ _)

theorem projectedProduct (ad : Adapted F X) (mean : backwardHeat P F X)
    (tr : Shift.Transition P F X (h/2).toNNReal K)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (hh : 0 < h) (hs : h ≤ T/2) (k x y : ℝ) :
    let t := (T-h).toNNReal
    let f := atZoom Φ X k (h/2) T x
    let g := atZoom Φ X k (h/2) T y
    ∀ᵐ w ∂P, ∀ Q : Measure Quad, Q.fst = (K (X t w)).map (pairAt (h/2) k x y) →
      P[f*g | F t] w = (∫ z, Φ z.1.1 * Φ z.1.2 ∂Q) := by
  let p := fun z : Pair => Φ z.1 * Φ z.2
  have mp : Measurable p := (mΦ.comp measurable_fst).mul (mΦ.comp measurable_snd)
  have m := pairMeas (h/2) k x y
  have i := (zoomObservation ad mean mΦ dom hh hs k x).2
  have j := (zoomObservation ad mean mΦ dom hh hs k y).2
  filter_upwards [cutProjection ad tr hh hs (mp.comp m) (i.integrable_mul j)] with w hw Q eq
  exact hw.2.trans (imageMean measurable_fst m mp eq).symm


theorem spliceFromKernel (path : Paths.PathData P F α μ X u) (mean : backwardHeat P F X)
    (mΦ : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (hm : 4*2^k ≤ M)
    (law : ∀ h : ℝ, 0 < h → h ≤ T/2 → ∃ K : Kernel FM FM,
      Shift.Transition P F X (h/2).toNNReal K ∧ kernelSquare K Φ k h M ∧
        ∀ ν, (∀ᵐ ξ ∂K ν, ξ ∈ Shift.regularMeasures) → ∀ x y,
          replacements (K ν) (h/2) k x y (sidePrice ν h k x y) (sidePrice ν h k y x)) :
    spliceInput P F Φ X k T := by
  refine ⟨M,1/2048,le_trans (by positivity) hm,by norm_num,?_⟩
  intro h x y hh hs _
  obtain ⟨K,tr,sq,cost⟩ := law h hh hs
  have l := projectedSide path.adapted mean tr mΦ dom hh hs hm sq x y
    (V:=fun z => z.2.1) measurable_fst.fst
  have r := projectedSide path.adapted mean tr mΦ dom hh hs hm sq y x
    (V:=fun z => z.2.2) measurable_fst.snd
  have p := projectedProduct path.adapted mean tr mΦ dom hh hs k x y
  filter_upwards [cutRegular path tr hh hs,l,r,p] with w gw lw rw' pw
  let ν := X (T-h).toNNReal w
  obtain ⟨Q,q,e,b,u,v⟩ := cost ν gw x y
  have ex : Q.map (fun z => z.1.1) = (K ν).map (focus (h/2) k x) := by
    have a := congrArg Measure.fst e
    change (Q.map Prod.fst).map Prod.fst = _ at a
    rw [Measure.map_map measurable_fst measurable_fst] at a
    exact a.trans (Measure.fst_map_prodMk (focusMeas _ _ _) (focusMeas _ _ _))
  have ey : Q.map (fun z => z.1.2) = (K ν).map (focus (h/2) k y) := by
    have a := congrArg Measure.snd e
    change (Q.map Prod.fst).map Prod.snd = _ at a
    rw [Measure.map_map measurable_snd measurable_fst] at a
    exact a.trans (Measure.snd_map_prodMk (focusMeas _ _ _) (focusMeas _ _ _))
  obtain ⟨fx,sx⟩ := lw Q ex u
  obtain ⟨fy,sy⟩ := rw' Q ey v
  rw [abs_sub_comm y x] at sy
  exact ⟨Q,q,by rw [ex,ey]; exact b,fx,fy,pw Q e,sx,sy⟩

end CriticalGeometry
