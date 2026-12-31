import Unified.DotTakeover.Survival.G19BFlow
import Unified.DotTakeover.Survival.G19BZone

open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open Unified.Local18 Unified.Shift Unified.Shift.Endpoint Unified.Resolve
open Unified.Resolve.Untilt Unified.Resolve.Occup
open scoped NNReal ENNReal Topology BoundedContinuousFunction Pointwise

noncomputable section
namespace SHEUnified.Group19
universe v
local notation "FM" => FiniteMeasure ℝ

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}
    {p : Parameters} {f : Probe} {t r R k l d C : ℝ} {n : ℕ} {J A : Set ℝ}

open Unified.Theory03 Unified.Theory03.Forward

theorem collar_far (ht : 0 < t) (ord : J.OrdConnected) (hR : 4 ≤ R)
    (wide : Real.exp (-(R^2)/32) ≤ smallFee d)
    {s y : ℝ} (hs : 0 < s) (hr : s ≤ remTime t n) (hy : y ∉ middle J R (remTime t n)) :
    windowHeat (stageSet J R t (n+1)) s y ≤ smallFee d * windowHeat (stageSet J R t n) s y := by
  obtain ⟨z,hz,push,sep⟩ := middle_shift ord (rem_pos ht n) hR hy
  have sub : ∀ x ∈ stageSet J R t (n+1), z+x ∈ stageSet J R t n := by
    rw [stageSet,rem_succ]
    exact push
  refine le_trans (window_translation (stage_meas ..) (stage_meas ..) hs
    (Real.exp_pos _).le sub ?_) (mul_le_mul_of_nonneg_right wide (kernel_window_bound _ hs y).1)
  intro x hx
  rw [stageSet,rem_succ] at hx
  exact shift_discount hs hr hz (sep x hx)

theorem collar_floor (ht : 0 < t) (hR : 4 ≤ R) {s y : ℝ} (hs : 0 < s)
    (hr : s ≤ remTime t n) (hy : y ∈ middle J R (remTime t n)) :
    floorHeat ≤ windowHeat (stageSet J R t n) s y :=
  middle_lower (rem_pos ht n) hR hs hr hy (integrable_heatKernel_sub hs y)
    (fun _ => heatKernel_nonneg _ _) (heatKernel 1 1) (fun _ he => scaled_kernel_floor hs he)

def baseAt (t : ℝ) (n : ℕ) := (pastTime t n).toNNReal
def finalAt (t : ℝ) (n : ℕ) := along (baseAt t n) t.toNNReal (halfCut n)
def smoothPole (t : ℝ) (n : ℕ) := t - remTime t n/4

theorem along_real (ht : 0 < t) (n : ℕ) (s : ℝ≥0) :
    (along (baseAt t n) t.toNNReal s:ℝ) = sliceTime t n s := by
  rw [along,NNReal.coe_add,NNReal.coe_mul,baseAt,Real.coe_toNNReal _ (past_bounds ht n).1,
    Real.coe_toNNReal _ ht.le]
  rfl

theorem final_real (ht : 0 < t) (n : ℕ) :
    (finalAt t n:ℝ) = pastTime t (n+1) := by
  rw [finalAt,along_real ht,sliceTime,half_real,pastTime,pastTime,rem_succ,remTime]
  ring

theorem final_before (ht : 0 < t) (n : ℕ) :
    (finalAt t n:ℝ) < smoothPole t n := by
  rw [final_real ht,pastTime,rem_succ,smoothPole]
  linarith [rem_pos ht n]

def bandProbe (ht : 0 < t) (fin : volume A ≠ ∞) (hl : 0 < l) (k : ℝ) (n : ℕ) : Probe :=
  windowProbe (⟨volume.restrict A,isFiniteMeasure_restrict.mpr fin⟩ : FM)
    (show 0 < remTime t n/4 by have := rem_pos ht n; positivity)
    (show 0 < l * (t^(k+1/2))⁻¹ by positivity)

theorem band_flow (ht : 0 < t) (fin : volume A ≠ ∞) (hl : 0 < l) (k : ℝ)
    {v : ℝ} (hv : v < smoothPole t n) (y : ℝ) :
    ((bandProbe ht fin hl k n).flow (smoothPole t n-v)).f y =
      (l * (t^(k+1/2))⁻¹) * windowHeat A (t-v) y := by
  have hd : 0 < remTime t n / 4 := by have := rem_pos ht n; positivity
  have hl' : 0 < l * (t^(k+1/2))⁻¹ := by positivity
  rw [bandProbe,probe_evolve (⟨volume.restrict A,isFiniteMeasure_restrict.mpr fin⟩ : FM)
    hd hl' (sub_pos.mpr hv) y,
    show smoothPole t n-v+remTime t n/4 = t-v by unfold smoothPole; ring]
  rfl

omit m in
theorem band_value (X : Paths.Process Ω) (ht : 0 < t) (fin : volume A ≠ ∞) (hl : 0 < l)
    (k : ℝ) {v : ℝ} (hv : v < smoothPole t n) (w : Ω) :
    ((bandProbe ht fin hl k n).flow (smoothPole t n-v)).test (X v.toNNReal w) =
      Real.exp (-(l * ((t^(k+1/2))⁻¹ * heatAt X t A v w))) := by
  simp only [Probe.test,Gaussian.pair,band_flow ht fin hl k hv,integral_const_mul,mul_assoc]
  rfl

omit m in
theorem band_retimed (X : Paths.Process Ω) (ht : 0 < t) (fin : volume A ≠ ∞) (hl : 0 < l)
    (k : ℝ) (n : ℕ) (s : ℝ≥0) (hs : s ≤ halfCut n) (w : Ω) :
    flowReading X (bandProbe ht fin hl k n) (smoothPole t n) (along (baseAt t n) t.toNNReal s) w =
      Real.exp (-(l * normalizedH X A t k n s w)) := by
  let a := along (baseAt t n) t.toNNReal s
  have h : (a:ℝ) < smoothPole t n :=
    (NNReal.coe_le_coe.mpr (along_mono (baseAt t n) t.toNNReal hs)).trans_lt (final_before ht n)
  have e := band_value X ht fin hl k h w
  rw [Real.toNNReal_coe] at e
  refine e.trans ?_
  rw [show (a:ℝ) = sliceTime t n s from along_real ht n s]
  rfl

set_option maxHeartbeats 1500000 in
theorem band_point (h : PhysicalData P F X u p)
    (ht : 0 < t) (hR : 4 ≤ R) (hl : 0 < l) (ne : J.Nonempty)
    (ord : J.OrdConnected) (wd : shortWidth J t)
    (wide : Real.exp (-(R^2)/32) ≤ smallFee d)
    (bal : (k+1/2)*(p.a-p.j) = (3-p.j)/2)
    {v : ℝ} (h₁ : pastTime t n ≤ v) (h₂ : v ≤ pastTime t (n+1)) (w : Ω)
    (mass : ∀ B : Set ℝ, MeasurableSet B →
      (X v.toNNReal w).toMeasure.real B ≤ ∫ y in B, (u v.toNNReal w y : ℝ))
    (hi : Integrable (rateSpace u p (bandProbe ht (stage_fin ne wd R n) hl k n)
      (smoothPole t n) v w))
    (x : ℝ) (hx : v = sliceTime t n x) :
    let H := slabRead X (stageSet J R t n) t k n
    let G := slabRead X (stageSet J R t (n+1)) t k n
    poleCharge H G d p.j l (x,w) ≤ t * nearPrice R p.a p.j / l^p.a *
      obsRate X u p.a p.j (bandProbe ht (stage_fin ne wd R n) hl k n)
        (smoothPole t n) v w := by
  let A := stageSet J R t n
  let B := stageSet J R t (n+1)
  let q := bandProbe ht (stage_fin ne wd R n) hl k n
  let Z := X v.toNNReal w
  let S := rateSpace u p q (smoothPole t n) v w
  let N := middle J R (remTime t n)
  let z := fun y => (u v.toNNReal w y : ℝ)
  have hv : 0 ≤ v := (past_bounds ht n).1.trans h₁
  have hp : v < smoothPole t n := h₂.trans_lt ((final_real ht n).symm.trans_lt (final_before ht n))
  have lag : 0 < t-v := sub_pos.mpr (h₂.trans_lt (past_bounds ht _).2)
  have ls : t-v ≤ remTime t n := by unfold pastTime at h₁; linarith
  obtain ⟨hn,hlen⟩ := middle_size (short_hull ne wd) (rem_le ht n) hR
  have hi₁ : Integrable (windowHeat A (t-v)) Z.toMeasure := power_heat_integrable Z lag A
  have nn : 0 ≤ S := fun y => mul_nonneg (Real.rpow_nonneg ((Probe.flow _ _).pos y) _)
    (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
  have cmp (y) (hy : y ∈ N) : (l*(t^(k+1/2))⁻¹*floorHeat)^p.a * z y ^ p.j ≤ S y := by
    unfold S rateSpace q
    rw [Real.coe_toNNReal _ hv,band_flow ht _ hl k hp]
    have pc := floorHeat_pos
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left (collar_floor ht hR lag ls hy) (by positivity))
        (zero_le_one.trans p.ha)) (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
  have mz : Measurable z :=
    NNReal.continuous_coe.measurable.comp (field_section h.pred v.toNNReal w)
  have key := local_clock (μ := Z.toMeasure) (N := N) (z := z) (S := S)
    (f := windowHeat A (t-v)) (g := windowHeat B (t-v))
    ht (nearLength_pos hR) floorHeat_pos hl (smallFee_pos d).le bal p.hj hn
    (middle_meas ..) hlen hi₁ (fun y => (kernel_window_bound A lag y).1)
    (fun y => (kernel_window_bound B lag y).1) (fun y => (kernel_window_bound B lag y).2)
    (fun y hy => collar_far ht ord hR wide lag ls hy) (mass N (middle_meas ..))
    mz (fun y => NNReal.coe_nonneg _) hi nn cmp
    (fun _ _ _ pos i ij => clock_holder p.hj pos i ij)
  dsimp only [poleCharge,slabRead,excess,obsRate]
  rw [← hx,band_value X ht _ hl k hp w]
  exact key

set_option maxHeartbeats 1500000 in
theorem band_both (h : PhysicalData P F X u p)
    (ht : 0 < t) (hR : 4 ≤ R) (hl : 0 < l) (ne : J.Nonempty)
    (ord : J.OrdConnected) (wd : shortWidth J t)
    (wide : Real.exp (-(R^2)/32) ≤ smallFee d)
    (bal : (k+1/2)*(p.a-p.j) = (3-p.j)/2) (n : ℕ)
    {E : Set Ω} (me : MeasurableSet[F (baseAt t n)] E) :
    let H := slabRead X (stageSet J R t n) t k n
    let G := slabRead X (stageSet J R t (n+1)) t k n
    let f := bandProbe ht (stage_fin ne wd R n) hl k n
    let Q := paidClock X u p f (smoothPole t n) l (baseAt t n) t.toNNReal
    LaplaceTest (P.restrict E) (normalizedH X (stageSet J R t n) t k n) Q (halfCut n) l p.a ∧
      ∀ᵐ w ∂P.restrict E, (∫⁻ x in timeSlab n, ENNReal.ofReal (poleCharge H G d p.j l (x,w))) ≤
        ENNReal.ofReal (nearPrice R p.a p.j) * Q (halfCut n) w := by
  let H := slabRead X (stageSet J R t n) t k n
  let G := slabRead X (stageSet J R t (n+1)) t k n
  let f := bandProbe ht (stage_fin ne wd R n) hl k n
  let b := baseAt t n
  let T := finalAt t n
  have before : (T:ℝ) < smoothPole t n := final_before ht n
  have i := drift_space (p := p) (f := f) (r := smoothPole t n) (u := u) (h.source f before)
  have pn : 0 ≤ nearPrice R p.a p.j := by
    have pf := floorHeat_pos
    have pl := nearLength_pos hR
    unfold nearPrice
    positivity
  have point : ∀ᵐ w ∂P, ∀ᵐ v ∂volume.restrict (Ioc (b:ℝ) (T:ℝ)),
      ∀ s ∈ Ioc 0 (halfCut n:ℝ), v = (b:ℝ)+(t.toNNReal:ℝ)*s →
        poleCharge H G d p.j l (s,w) ≤ (t.toNNReal:ℝ)*nearPrice R p.a p.j/l^p.a *
          obsRate X u p.a p.j f (smoothPole t n) v w := by
    rw [Real.coe_toNNReal _ ht.le]
    filter_upwards [i,h.mass T] with w hi hm
    have iz := ae_mono (physical_sub b T) hi
    have im := ae_mono (physical_sub b T) hm
    filter_upwards [iz,im,ae_restrict_mem measurableSet_Ioc] with v hiv mv hv x _ hx
    have left : pastTime t n ≤ v := by
      have e : (b:ℝ) = pastTime t n := Real.coe_toNNReal _ (past_bounds ht n).1
      exact e.symm.trans_le hv.1.le
    have right : v ≤ pastTime t (n+1) := hv.2.trans_eq (final_real ht n)
    refine band_point h ht hR hl ne ord wd wide bal left right w mv hiv x ?_
    rw [hx,sliceTime,show (b:ℝ) = pastTime t n from Real.coe_toNNReal _ (past_bounds ht n).1]
  have out := affine_test_and_clock (b := b) (T := t.toNNReal) (S := halfCut n) (α := p.a)
    (actual_observation h f before) (Real.toNNReal_pos.mpr ht) hl
    (band_retimed X ht (stage_fin ne wd R n) hl k n) me pn
    (fun s w => poleCharge H G d p.j l (s,w)) point
  rw [half_real] at out
  exact out

end SHEUnified.Group19
end

#check @SHEUnified.Group19.collar_far
#print axioms SHEUnified.Group19.collar_far
#check @SHEUnified.Group19.collar_floor
#print axioms SHEUnified.Group19.collar_floor
#check @SHEUnified.Group19.baseAt
#print axioms SHEUnified.Group19.baseAt
#check @SHEUnified.Group19.finalAt
#print axioms SHEUnified.Group19.finalAt
#check @SHEUnified.Group19.smoothPole
#print axioms SHEUnified.Group19.smoothPole
#check @SHEUnified.Group19.along_real
#print axioms SHEUnified.Group19.along_real
#check @SHEUnified.Group19.final_real
#print axioms SHEUnified.Group19.final_real
#check @SHEUnified.Group19.final_before
#print axioms SHEUnified.Group19.final_before
#check @SHEUnified.Group19.bandProbe
#print axioms SHEUnified.Group19.bandProbe
#check @SHEUnified.Group19.band_flow
#print axioms SHEUnified.Group19.band_flow
#check @SHEUnified.Group19.band_value
#print axioms SHEUnified.Group19.band_value
#check @SHEUnified.Group19.band_retimed
#print axioms SHEUnified.Group19.band_retimed
#check @SHEUnified.Group19.band_point
#print axioms SHEUnified.Group19.band_point
#check @SHEUnified.Group19.band_both
#print axioms SHEUnified.Group19.band_both
