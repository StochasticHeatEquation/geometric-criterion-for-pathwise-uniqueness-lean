import Unified.Local16.Homogeneous
import Unified.DotTakeover.StableFour
noncomputable section
open MeasureTheory Filter Set Unified.Stable ProbabilityTheory SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.DotTakeover.StableRate
open Unified.Theory09 StableCylinder

theorem marks_scale_signed (a : Index) {f : ℝ → ℝ} (hf : Measurable f) (h0 : f 0 = 0)
    (hi : Integrable f (marks a)) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun b => f (r*b)) (marks a) ∧
      (∫ b, f (r*b) ∂marks a) = r^a.val * (∫ b, f b ∂marks a) := by
  have hs := Unified.Local16.marks_scale a hf.enorm (by simp [h0]) hr
  have hI : Integrable (fun b => f (r*b)) (marks a) := by
    refine ⟨(hf.comp (measurable_const_mul r)).aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    rw [hs]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hasFiniteIntegral_iff_eNorm.mp hi.2)
  refine ⟨hI,?_⟩
  have hpos := Unified.Local16.marks_scale a hf.ennreal_ofReal (by simp [h0]) hr
  have hneg := Unified.Local16.marks_scale a hf.neg.ennreal_ofReal (by simp [h0]) hr
  simp only [Pi.neg_apply] at hneg
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hI,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,hpos,hneg,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg hr _)]
  ring

theorem pow_amplitude (a : Index) (γ : ℝ) (z : ℝ≥0) :
    ((z:ℝ)^γ)^a.val = (z:ℝ)^(a.val*γ) := by
  rw [← Real.rpow_mul z.coe_nonneg, mul_comm γ]

theorem right_remainder_zero (V : FiniteMeasure ℝ → ℝ) (ρ : FiniteMeasure ℝ) (y : ℝ) :
    physicalRemainder V ρ y 0 = 0 := by
  have h : Unified.NG.move ρ y 0 = ρ := by
    apply FiniteMeasure.toMeasure_injective
    simp [Unified.NG.move]
  simp [physicalRemainder,h]

theorem physical_rate_scale {V : FiniteMeasure ℝ → ℝ} (a : Index)
    (γ : ℝ) (z : ℝ≥0) (ρ : FiniteMeasure ℝ) (y : ℝ)
    (hm : Measurable (physicalRemainder V ρ y))
    (hi : Integrable (physicalRemainder V ρ y) (marks a)) :
    Integrable (fun b => physicalRemainder V ρ y ((z:ℝ)^γ * max b 0)) (marks a) ∧
    (∫ b, physicalRemainder V ρ y ((z:ℝ)^γ * max b 0) ∂marks a) =
      (z:ℝ)^(a.val*γ) * (∫ b, physicalRemainder V ρ y b ∂marks a) := by
  have h := marks_scale_signed a hm (right_remainder_zero V ρ y) hi
    (Real.rpow_nonneg z.coe_nonneg γ)
  have he : (fun b => physicalRemainder V ρ y ((z:ℝ)^γ * b)) =ᵐ[marks a]
      fun b => physicalRemainder V ρ y ((z:ℝ)^γ * max b 0) := by
    filter_upwards [marks_pos a] with b hb
    rw [max_eq_left hb.le]
  exact ⟨h.1.congr he,(integral_congr_ae he.symm).trans (h.2.trans (by rw [pow_amplitude]))⟩

#print axioms marks_scale_signed
#print axioms physical_rate_scale
open Unified.NG ShapeCutoff ShapeStableMean ShapeStableBand
open Unified.Stable.Laplace
open _root_.Theory05.Walsh.Grid

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
  {a : Index} {D : MarkedPRM a P F} {μ : FiniteMeasure ℝ}
  {X : Paths.Process Ω} {u : Paths.Field Ω} {γ : ℝ}
  {ι : Type*} [Fintype ι] {φ : (ι → ℝ) → ℝ}

theorem growth_mark_path_integrable (S : LocalSolution D γ μ X u)
    {b : ι → ℝ → ℝ} (hb : ∀ i, BoundedTest (b i))
    (A : ℝ) (hA : 0 < A) (cap : ℕ) (T t : ℝ≥0)
    (hφ : ContDiff ℝ 2 φ) {C : ℝ} (hC : 0 ≤ C)
    (hGrowth : ∀ ν : FiniteMeasure ℝ, |φ (fun i => Gaussian.pair ν (b i))| ≤ C*(1+(ν.mass:ℝ))) :
    let σ := shapeStop X u A (a.val*γ) cap T t
    let θ := endTime σ T
    ∀ᵐ ω ∂P, IntegrableOn (markError X γ u b φ ω) (before (θ ω)) (intensity a) := by
  intro σ θ
  have hs (ω) : σ ω ≤ (Clock.massStop (fun t => X t ω) T cap : WithTop ℝ≥0) :=
    (min_le_right ..).trans (min_le_left ..)
  have ht (ω) : σ ω ≤ T := (hs ω).trans (WithTop.coe_le_coe.mpr (Clock.massStop_le ..))
  have hcap (ω) : θ ω ≤ Clock.massStop (fun t => X t ω) T cap := by
    rw [← WithTop.coe_le_coe,endTime_eq ht]
    exact hs ω
  obtain ⟨L,hL,hBound,_⟩ := cutFamily_bounds hb
  let R := L*(cap:ℝ)+L+2
  have hR : 0 < R := by positivity
  obtain ⟨K,hK,hDom⟩ := growth_cut_jump_dom S hb hφ hL hC (fun i y => (hBound i y).1)
      hGrowth cap hcap hR le_rfl
  obtain ⟨B,hB,hPaid⟩ := envelope_paid S 1 zero_le_one A cap T t
  change ∀ ω, spent a (fun z => markField γ u (fun _ => (1:ℝ)) z.1 z.2) ω (θ ω) ≤ B at hPaid
  filter_upwards [S.paths.cadlag,hDom] with ω hx hd
  let ν := (intensity a).restrict (before (θ ω))
  let r := fun p : Point => markField γ u (fun _ => (1:ℝ)) ω p
  let w := fun p => K*(Stable.cost (r p)).toReal
  let Yn := fun n => markError X γ u b (vectorCutSeq φ R hR n) ω
  let Y := markError X γ u b φ ω
  have hr := markField_measurable S.paths.predictable γ (f:=fun _ => (1:ℝ)) measurable_const ω
  have hcost : (∫⁻ p, Stable.cost (r p) ∂ν) ≤ B := hPaid ω
  have hw : Integrable w ν := (integrable_toReal_of_lintegral_ne_top
    (cost_cont.measurable.comp hr).aemeasurable (ne_top_of_le_ne_top hB.ne hcost)).const_mul _
  have hLmeas := pastVector_meas_uncut hb ω hx
  have hGmeas := markVector_meas_uncut S hb ω
  have hYm (n) : Measurable (Yn n) := by
    obtain ⟨C,hC⟩ := vectorCut_bounded hφ (R+(n:ℝ)) (hR.trans_le (le_add_of_nonneg_right (by positivity)))
    exact vectorError_meas (vectorError_cont hC) hLmeas hGmeas
  have hlim : ∀ᵐ p ∂ν, Tendsto (fun n => Yn n p) atTop (𝓝 (Y p)) :=
    ae_of_all _ fun p => tendsto_const_nhds.congr' ((markError_vectorCut_eventually (φ := φ) (b:=b) R hR ω p).mono fun n h => h.symm)
  have hMeas := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hYm n).aestronglyMeasurable) hlim
  have hBoundY : ∀ᵐ p ∂ν, ‖Y p‖ ≤ w p := by
    filter_upwards [ae_restrict_mem (before_meas _),ae_restrict_of_ae (no_fixed_time a 0),hlim] with p hle hp hl
    exact le_of_tendsto hl.norm (.of_forall fun n => hd p (lt_of_le_of_ne bot_le hp.symm) hle n)
  exact hw.mono' hMeas hBoundY

theorem cylinder_mark_path_integrable {V H : FiniteMeasure ℝ → ℝ} (hv : Cylinder V H)
    (S : LocalSolution D γ μ X u) (A : ℝ) (hA : 0 < A) (n : ℕ) (T t : ℝ≥0)
    {C : ℝ} (hC : 0 ≤ C) (hGrowth : ∀ ν, |V ν| ≤ C*(1+(ν.mass:ℝ))) :
    let σ := shapeStop X u A (a.val*γ) n T t
    let θ := endTime σ T
    ∀ᵐ ω ∂P, IntegrableOn (physicalMark V X γ u ω) (before (θ ω)) (intensity a) := by
  obtain ⟨d,f,φ,hf,hφ,he,hd⟩ := hv
  have hg : ∀ ρ : FiniteMeasure ℝ, |φ (fun i => Gaussian.pair ρ (f i))| ≤ C*(1+(ρ.mass:ℝ)) :=
    fun ρ => by change |φ (origin ρ f)| ≤ _; rw [he]; exact hGrowth ρ
  have hV : (fun ν => φ (origin ν f)) = V := funext he
  have hM : markError X γ u f φ = physicalMark V X γ u :=
    (markError_eq_physical hf hφ).trans (congrArg (fun V => physicalMark V X γ u) hV)
  have h := growth_mark_path_integrable S (fun i => test_bounded (hf i)) A hA n T t hφ hC hg
  simp only [hM] at h
  exact h

#print axioms growth_mark_path_integrable
#print axioms cylinder_mark_path_integrable
theorem marks_scale_signed_reverse (a : Index) {f : ℝ → ℝ} (hf : Measurable f) (h0 : f 0 = 0)
    {r : ℝ} (hr : 0 ≤ r) (hi : Integrable (fun b => f (r*b)) (marks a)) :
    (∫ b, f (r*b) ∂marks a) = r^a.val * (∫ b, f b ∂marks a) := by
  rcases hr.eq_or_lt with hr|hr
  · subst r
    simp [h0,Real.zero_rpow (zero_lt_one.trans a.property.1).ne']
  have hs := Unified.Local16.marks_scale a hf.eNorm (by simp [h0]) hr.le
  have ht := hasFiniteIntegral_iff_eNorm.mp hi.2
  rw [hs] at ht
  have hfint : Integrable f (marks a) := by
    refine ⟨hf.aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    by_contra! hh
    rw [top_le_iff.mp hh,ENNReal.mul_top (by
      exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr _)).ne')] at ht
    exact (lt_irrefl ⊤) ht
  exact (marks_scale_signed a hf h0 hfint hr.le).2

theorem physical_rate_scale_reverse {V : FiniteMeasure ℝ → ℝ} (a : Index)
    (γ : ℝ) (z : ℝ≥0) (ρ : FiniteMeasure ℝ) (y : ℝ)
    (hm : Measurable (physicalRemainder V ρ y))
    (hi : Integrable (fun b => physicalRemainder V ρ y ((z:ℝ)^γ * max b 0)) (marks a)) :
    (∫ b, physicalRemainder V ρ y ((z:ℝ)^γ * max b 0) ∂marks a) =
      (z:ℝ)^(a.val*γ) * (∫ b, physicalRemainder V ρ y b ∂marks a) := by
  have he : (fun b => physicalRemainder V ρ y ((z:ℝ)^γ * b)) =ᵐ[marks a]
      fun b => physicalRemainder V ρ y ((z:ℝ)^γ * max b 0) := by
    filter_upwards [marks_pos a] with b hb
    rw [max_eq_left hb.le]
  have h := marks_scale_signed_reverse a hm (right_remainder_zero V ρ y)
    (Real.rpow_nonneg z.coe_nonneg γ) (hi.congr he.symm)
  exact (integral_congr_ae he.symm).trans (h.trans (by rw [pow_amplitude]))

def spatialGenerator (a : Index) (V : FiniteMeasure ℝ → ℝ) (X : Paths.Process Ω)
    (γ : ℝ) (u : Paths.Field Ω) (ω : Ω) (s : ℝ) :=
  ∫ y, (u s.toNNReal ω y : ℝ)^(a.val*γ) *
    (∫ b, physicalRemainder V (preState X (ω,s)) y b ∂marks a)

theorem spatialGenerator_markBill {V : FiniteMeasure ℝ → ℝ}
    (hm : ∀ ρ y, Measurable (physicalRemainder V ρ y))
    (ω : Ω) (T : ℝ≥0)
    (hi : IntegrableOn (physicalMark V X γ u ω) (before T) (intensity a)) :
    IntegrableOn (spatialGenerator a V X γ u ω) (Ioc (0:ℝ) T) ∧
      (∫ s in Ioc (0:ℝ) T, spatialGenerator a V X γ u ω s) =
        ∫ p in before T, physicalMark V X γ u ω p ∂intensity a := by
  let f := physicalMark V X γ u ω
  obtain ⟨hInt,hEq⟩ := signed_rate_integral a f T hi
  have ht : before T =ᵐ[intensity a] Ioc 0 T ×ˢ univ := by
    filter_upwards [no_fixed_time a 0] with p hp
    have hpos : 0 < p.1 := lt_of_le_of_ne bot_le hp.symm
    simp [before,hpos]
  have hI := hi
  unfold IntegrableOn at hI
  rw [Measure.restrict_congr_set ht,intensity,← Measure.restrict_prod_eq_prod_univ] at hI
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have hpre : NNReal.toReal ⁻¹' Ioc (0:ℝ) (T:ℝ) = Ioc 0 T := by ext; simp
  have hmap : Measure.map NNReal.toReal
      (((volume : Measure ℝ).comap NNReal.toReal).restrict (Ioc 0 T)) =
      volume.restrict (Ioc (0:ℝ) (T:ℝ)) := by
    rw [← hpre,← Measure.restrict_map he.measurable measurableSet_Ioc,
      he.map_comap,NNReal.range_coe,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (show Ioc (0:ℝ) (T:ℝ) ⊆ Ici 0 from fun _ hx => hx.1.le)]
  have htime : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) T),
      Integrable (fun q : ℝ × ℝ => f (s.toNNReal,q)) (volume.prod (marks a)) := by
    rw [← hmap,he.ae_map_iff]
    simpa only [Real.toNNReal_coe] using hI.prod_right_ae
  have hs : signedMarkRate a f =ᵐ[volume.restrict (Ioc (0:ℝ) T)] spatialGenerator a V X γ u ω := by
    filter_upwards [htime] with s hsi
    rw [signedMarkRate,integral_prod _ hsi,spatialGenerator]
    apply integral_congr_ae
    filter_upwards [hsi.prod_right_ae] with y hy
    let ρ := preState X (ω,s)
    change (∫ b, physicalRemainder V ρ y (markField γ u (fun _ => (1:ℝ)) ω (s.toNNReal,y,b)) ∂marks a) = _
    simp only [markField,one_mul]
    exact physical_rate_scale_reverse a γ (u s.toNNReal ω y) ρ y (hm ρ y)
      (by simpa only [f,physicalMark,ρ,preState,markField,one_mul] using hy)
  exact ⟨hInt.congr hs,(integral_congr_ae hs.symm).trans hEq⟩

#print axioms marks_scale_signed_reverse
#print axioms physical_rate_scale_reverse
#print axioms spatialGenerator_markBill
end Unified.DotTakeover.StableRate
