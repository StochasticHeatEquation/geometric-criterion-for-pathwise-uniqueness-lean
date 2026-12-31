import Unified.DotTakeover.Survival.G19BAnalytic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.LocalProperty

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {Y : ℝ≥0 → Ω → ℝ} {rate : ℝ → Ω → ℝ} {V b T S : ℝ≥0} {α l : ℝ}

def pricePaid (rate : ℝ → Ω → ℝ) (b t : ℝ≥0) (w : Ω) :=
  paid (fun v => rate v w) b t

/-- A bounded-time drift identity at the actual physical observation times. -/
structure AffineObservation (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (Y : ℝ≥0 → Ω → ℝ) (rate : ℝ → Ω → ℝ) (V : ℝ≥0) : Prop where
  ad : Adapted F Y
  path : ∀ᵐ w ∂P, IsCadlag (fun s => Y s w)
  int : ∀ s, Integrable (Y s) P
  nn : ∀ v w, 0 ≤ rate v w
  integ : Integrable (Function.uncurry rate) ((volume.restrict (Ioc 0 (V:ℝ))).prod P)
  meas : ∀ b t, Measurable[F t] (pricePaid rate b t)
  bal : ∀ {s t : ℝ≥0}, s ≤ t → t ≤ V → ∀ {B : Set Ω}, MeasurableSet[F s] B →
    (∫ w in B, Y t w ∂P) = (∫ w in B, Y s w ∂P) +
      ∫ w in B, (∫ v in Ioc (s:ℝ) (t:ℝ), rate v w) ∂P

variable [IsProbabilityMeasure P]
theorem affine_integrable (h : AffineObservation P F Y rate V)
    (b : ℝ≥0) {s : ℝ≥0} (hs : s ≤ V) : Integrable (pricePaid rate b s) P := by
  have sub : Ioc (b:ℝ) (s:ℝ) ⊆ Ioc 0 (V:ℝ) :=
    Ioc_subset_Ioc b.coe_nonneg (NNReal.coe_le_coe.mpr hs)
  exact (h.integ.mono_measure (Measure.prod_mono (Measure.restrict_mono sub le_rfl)
    le_rfl)).integral_prod_right

theorem affine_balance (h : AffineObservation P F Y rate V) {b s v : ℝ≥0}
    (hb : b ≤ s) (hs : s ≤ v) (hv : v ≤ V) {B : Set Ω} (mB : MeasurableSet[F s] B) :
    (∫ w in B, Y v w ∂P) = (∫ w in B, Y s w ∂P) +
      ((∫ w in B, pricePaid rate b v w ∂P) - ∫ w in B, pricePaid rate b s w ∂P) := by
  refine (h.bal hs hv mB).trans (congrArg (_ + ·) ?_)
  rw [← integral_sub (affine_integrable h b hv).integrableOn
    (affine_integrable h b (hs.trans hv)).integrableOn]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [h.integ.prod_left_ae] with w hw
  exact paid_increment (f := fun y => rate y w) hb hs
    (hw.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hv)) le_rfl))

theorem stop_cadlag {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (S : ℝ≥0) :
    IsCadlag (fun t => f (min S t)) := by
  constructor
  · intro t
    change Tendsto (fun t => f (min S t)) (𝓝[>] t) (𝓝 (f (min S t)))
    by_cases h : t < S
    · rw [min_eq_right h.le]
      refine (hf.isRightContinuous t).tendsto.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with s hs
      exact congrArg f (min_eq_right (le_of_lt hs)).symm
    have p := le_of_not_gt h
    rw [min_eq_left p]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact congrArg f (min_eq_left (p.trans (le_of_lt hs))).symm
  intro t
  by_cases h : t ≤ S
  · refine ⟨f.leftLim t,(hf.tendsto_nhdsLT_leftLim t).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact congrArg f (min_eq_right ((le_of_lt hs).trans h)).symm
  refine ⟨f S,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (lt_of_not_ge h))] with s hs
  exact congrArg f (min_eq_left (le_of_lt hs)).symm

def affineCut (b T S : ℝ≥0) (s : ℝ≥0) := along b T (min S s)

theorem affineCut_zero (b T S : ℝ≥0) : affineCut b T S 0 = b := by simp [affineCut,along]

theorem affineCut_mono (b T S : ℝ≥0) : Monotone (affineCut b T S) :=
  fun _ _ h => along_mono b T (min_le_min le_rfl h)

def affinePast (F : Filtration ℝ≥0 m) (b T S : ℝ≥0) : Filtration ℝ≥0 m :=
  ⟨fun s => F (affineCut b T S s), fun _ _ h => F.mono (affineCut_mono b T S h),fun _ => F.le _⟩


def affineNoise (Y : ℝ≥0 → Ω → ℝ) (rate : ℝ → Ω → ℝ)
    (α l : ℝ) (b T S : ℝ≥0) (s : ℝ≥0) (w : Ω) :=
  (Y (affineCut b T S s) w - pricePaid rate b (affineCut b T S s) w - Y b w) / l^α

omit m in
theorem affineNoise_zero (Y : ℝ≥0 → Ω → ℝ) (rate : ℝ → Ω → ℝ)
    (α l : ℝ) (b T S : ℝ≥0) : affineNoise Y rate α l b T S 0 = 0 := by
  funext w
  simp [affineNoise,affineCut_zero,pricePaid,paid]

theorem affineNoise_path (h : AffineObservation P F Y rate (along b T S))
    (ht : 0 < T) (α l : ℝ) :
    ∀ᵐ w ∂P, IsCadlag (fun s => affineNoise Y rate α l b T S s w) := by
  filter_upwards [h.path,h.integ.prod_left_ae] with w hw hi
  have hc := stop_cadlag (cadlag_along hw b ht) S
  have hd := paid_path (f := fun y => rate y w) (b := b) (T := T) (S := S) hi
  exact (hc.sub hd.isCadlag).continuous_comp
    ((continuous_id.sub (continuous_const (y := Y b w))).div_const (l^α))

set_option maxHeartbeats 1100000 in
theorem affineNoise_martingale (h : AffineObservation P F Y rate (along b T S))
    (α l : ℝ) {E : Set Ω} (me : MeasurableSet[F b] E) :
    Martingale (affineNoise Y rate α l b T S) (affinePast F b T S) (P.restrict E) := by
  let c := affineCut b T S
  have before (s) : b ≤ c s := along_le b T (min S s)
  have early (s) : c s ≤ along b T S := along_mono b T (min_le_left S s)
  have mx (s) : Measurable[F s] (Y s) := h.ad s
  have sm (s) : StronglyMeasurable[F (c s)] (affineNoise Y rate α l b T S s) :=
    ((((mx (c s)).sub (h.meas b (c s))).sub
      ((mx b).mono (F.mono (before s)) le_rfl)).div_const _).stronglyMeasurable
  have ix := h.int
  have idr (s) := affine_integrable h b (early s)
  have hi (s) : Integrable (affineNoise Y rate α l b T S s) (P.restrict E) :=
    ((((ix (c s)).sub (idr s)).sub (ix b)).div_const _).integrableOn
  refine ⟨sm,fun {s t} hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le (c s)) (hi t)
    (fun _ _ _ => (hi s).integrableOn) ?_ (sm s).aestronglyMeasurable).symm
  intro B hb _
  have mb : MeasurableSet[F (c s)] B := hb
  have bal := affine_balance h (before s) (affineCut_mono b T S hst) (early t)
    (mb.inter (F.mono (before s) E me))
  rw [Measure.restrict_restrict (F.le _ _ mb)]
  unfold affineNoise
  rw [integral_div,integral_div,
    integral_sub ((ix (c s)).sub' (idr s)).integrableOn (ix b).integrableOn,
    integral_sub ((ix (c t)).sub' (idr t)).integrableOn (ix b).integrableOn,
    integral_sub (ix _).integrableOn (idr s).integrableOn,
    integral_sub (ix _).integrableOn (idr t).integrableOn,bal]
  ring


def affineClock (rate : ℝ → Ω → ℝ) (α l : ℝ) (b T s : ℝ≥0) (w : Ω) :=
  ENNReal.ofReal (pricePaid rate b (along b T s) w / l^α)

/-- The conclusion is the full body of Unified.Local18.LaplaceTest. -/
theorem affine_laplace (h : AffineObservation P F Y rate (along b T S)) (ht : 0 < T)
    (hl : 0 < l) {H : ℝ≥0 → Ω → ℝ}
    (matchH : ∀ s ≤ S, ∀ w, Y (along b T s) w = Real.exp (-(l * H s w)))
    {E : Set Ω} (me : MeasurableSet[F b] E) :
    ∃ (G : Filtration ℝ≥0 m) (M : ℝ≥0 → Ω → ℝ),
      M 0 = 0 ∧ Locally (fun Z => Martingale Z G (P.restrict E)) G M (P.restrict E) ∧
      (∀ᵐ w ∂P.restrict E, IsCadlag (fun s => M s w)) ∧
      ∀ s ≤ S, ∀ᵐ w ∂P.restrict E, ∃ d : ℝ≥0, affineClock rate α l b T s w = (d : ℝ≥0∞) ∧
        Real.exp (-(l * H s w)) = Real.exp (-(l * H 0 w)) + l^α * (M s w + d) := by
  refine ⟨affinePast F b T S,affineNoise Y rate α l b T S,affineNoise_zero ..,
    Locally.of_prop (affineNoise_martingale h α l me),
    ae_restrict_of_ae (affineNoise_path h ht α l),?_⟩
  intro s hs
  have hp := Real.rpow_pos_of_pos hl α
  refine ae_of_all _ fun w => ?_
  have nn : 0 ≤ pricePaid rate b (along b T s) w := integral_nonneg fun _ => h.nn _ _
  let z : ℝ≥0 := ⟨pricePaid rate b (along b T s) w / l^α,div_nonneg nn hp.le⟩
  refine ⟨z,ENNReal.ofReal_coe_nnreal (p := z),?_⟩
  have hz : (z:ℝ) = pricePaid rate b (along b T s) w / l^α := rfl
  have init := matchH 0 bot_le w
  rw [show along b T 0 = b by simp [along]] at init
  rw [← matchH s hs w,← init,affineNoise,affineCut,min_eq_right hs,hz]
  field_simp
  ring


theorem affine_comparison (h : AffineObservation P F Y rate (along b T S)) (ht : 0 < T)
    (hl : 0 < l) {K : ℝ} (hk : 0 ≤ K) (cost : ℝ → Ω → ℝ)
    (point : ∀ᵐ w ∂P, ∀ᵐ v ∂volume.restrict (Ioc (b:ℝ) (along b T S:ℝ)),
      ∀ s ∈ Ioc 0 (S:ℝ), v = (b:ℝ)+(T:ℝ)*s → cost s w ≤ (T:ℝ)*K/l^α * rate v w) :
    ∀ᵐ w ∂P, (∫⁻ s in Ioc 0 (S:ℝ), ENNReal.ofReal (cost s w)) ≤
      ENNReal.ofReal K * affineClock rate α l b T S w := by
  have sub : Ioc (b:ℝ) (along b T S:ℝ) ⊆ Ioc 0 (along b T S:ℝ) :=
    Ioc_subset_Ioc_left b.coe_nonneg
  filter_upwards [point,h.integ.prod_left_ae] with w hp hi
  exact affine_budget (show 0 < (T:ℝ) from ht) hk (Real.rpow_pos_of_pos hl α)
    (fun s => cost s w) (fun v => rate v w)
    (hi.mono_measure (Measure.restrict_mono sub le_rfl)) (fun v => h.nn v w) hp

theorem affine_test_and_clock (h : AffineObservation P F Y rate (along b T S)) (ht : 0 < T)
    (hl : 0 < l) {H : ℝ≥0 → Ω → ℝ}
    (matchH : ∀ s ≤ S, ∀ w, Y (along b T s) w = Real.exp (-(l * H s w)))
    {E : Set Ω} (me : MeasurableSet[F b] E)
    {K : ℝ} (hk : 0 ≤ K) (cost : ℝ → Ω → ℝ)
    (point : ∀ᵐ w ∂P, ∀ᵐ v ∂volume.restrict (Ioc (b:ℝ) (along b T S:ℝ)),
      ∀ s ∈ Ioc 0 (S:ℝ), v = (b:ℝ)+(T:ℝ)*s → cost s w ≤ (T:ℝ)*K/l^α * rate v w) :
    let Q := affineClock rate α l b T
    (∃ (G : Filtration ℝ≥0 m) (M : ℝ≥0 → Ω → ℝ),
      M 0 = 0 ∧ Locally (fun Z => Martingale Z G (P.restrict E)) G M (P.restrict E) ∧
      (∀ᵐ w ∂P.restrict E, IsCadlag (fun s => M s w)) ∧
      ∀ s ≤ S, ∀ᵐ w ∂P.restrict E, ∃ d : ℝ≥0, Q s w = (d : ℝ≥0∞) ∧
        Real.exp (-(l * H s w)) = Real.exp (-(l * H 0 w)) + l^α * (M s w + d)) ∧
    ∀ᵐ w ∂P.restrict E, (∫⁻ s in Ioc 0 (S:ℝ), ENNReal.ofReal (cost s w)) ≤
      ENNReal.ofReal K * Q S w :=
  ⟨affine_laplace h ht hl matchH me,
    ae_restrict_of_ae (affine_comparison h ht hl hk cost point)⟩

end SHEUnified.Group19
end

#check @SHEUnified.Group19.pricePaid
#print axioms SHEUnified.Group19.pricePaid
#check @SHEUnified.Group19.AffineObservation
#print axioms SHEUnified.Group19.AffineObservation
#check @SHEUnified.Group19.affine_integrable
#print axioms SHEUnified.Group19.affine_integrable
#check @SHEUnified.Group19.affine_balance
#print axioms SHEUnified.Group19.affine_balance
#check @SHEUnified.Group19.stop_cadlag
#print axioms SHEUnified.Group19.stop_cadlag
#check @SHEUnified.Group19.affineCut
#print axioms SHEUnified.Group19.affineCut
#check @SHEUnified.Group19.affineCut_zero
#print axioms SHEUnified.Group19.affineCut_zero
#check @SHEUnified.Group19.affineCut_mono
#print axioms SHEUnified.Group19.affineCut_mono
#check @SHEUnified.Group19.affinePast
#print axioms SHEUnified.Group19.affinePast
#check @SHEUnified.Group19.affineNoise
#print axioms SHEUnified.Group19.affineNoise
#check @SHEUnified.Group19.affineNoise_zero
#print axioms SHEUnified.Group19.affineNoise_zero
#check @SHEUnified.Group19.affineNoise_path
#print axioms SHEUnified.Group19.affineNoise_path
#check @SHEUnified.Group19.affineNoise_martingale
#print axioms SHEUnified.Group19.affineNoise_martingale
#check @SHEUnified.Group19.affineClock
#print axioms SHEUnified.Group19.affineClock
#check @SHEUnified.Group19.affine_laplace
#print axioms SHEUnified.Group19.affine_laplace
#check @SHEUnified.Group19.affine_comparison
#print axioms SHEUnified.Group19.affine_comparison
#check @SHEUnified.Group19.affine_test_and_clock
#print axioms SHEUnified.Group19.affine_test_and_clock
