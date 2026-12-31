import Unified.Theory15.WeakPastDetectionWindows

/-! Reduction to bounded transportation cost, allowing rare large outputs.
The cost may be controlled by any integrable envelope, so no measurability
of total variation as a function of the pair needs to be assumed. -/
open MeasureTheory Filter Set SheTheorem
open ProbabilityTheory hiding moment moment_zero
open scoped NNReal ENNReal Topology ContDiff
noncomputable section
namespace Unified.Local17.Physical
variable {K : Law} {k b d L A : ℝ} {μ ν : FM} {f : State → ℝ}

def boundaryTransport (K : Law) (k b d : ℝ) (μ ν : FM) : Prop :=
  ∃ (p : Measure (FM × FM)) (c : FM × FM → ℝ), IsProbabilityMeasure p ∧
    p.map Prod.fst = full K k b μ ∧ p.map Prod.snd = full K k b ν ∧
    Integrable c p ∧ (∫ w, c w ∂p) ≤ d ∧ ∀ᵐ w ∂p, min 1 (gap w.1 w.2) ≤ c w

theorem boundary_transport_of_good_set {p : Measure (FM × FM)} [IsProbabilityMeasure p]
    (u : p.map Prod.fst = full K k b μ) (v : p.map Prod.snd = full K k b ν)
    {G : Set (FM × FM)} (mg : MeasurableSet G) (hd : 0 < d)
    (near : ∀ᵐ w ∂p, w ∈ G → gap w.1 w.2 ≤ d/2) (rare : p.real Gᶜ ≤ d/2) :
    boundaryTransport K k b d μ ν := by
  have i : Integrable (Gᶜ.indicator (1 : FM × FM → ℝ)) p :=
    (integrable_const (1:ℝ)).indicator mg.compl
  let c := fun w => d/2 + Gᶜ.indicator (1 : FM × FM → ℝ) w
  refine ⟨p,c,inferInstance,u,v,(integrable_const _).add i,?_,?_⟩
  · unfold c
    rw [integral_add (integrable_const _) i,integral_const,probReal_univ,one_smul,
      integral_indicator_one mg.compl]
    linarith
  · filter_upwards [near] with w hw
    unfold c
    by_cases h : w ∈ G
    · rw [indicator_of_notMem (show w ∉ Gᶜ from fun hn => hn h),add_zero]
      exact (min_le_right _ _).trans (hw h)
    rw [indicator_of_mem (mem_compl h),Pi.one_apply]
    exact (min_le_left _ _).trans (le_add_of_nonneg_left (by positivity))

theorem boundary_transport_of_order (hb : b ∈ Ioc (0:ℝ) 1)
    (heat : ∀ ξ, heatRead K b ξ)
    {p : Measure (FM × FM)} (joint : orderedFullLaw K k b μ ν p)
    (le : (ν : Measure ℝ) ≤ (μ : Measure ℝ))
    (small : b ^ (-k) * moment (variation μ ν) (1+127*b) ≤ d) :
    boundaryTransport K k b d μ ν := by
  obtain ⟨pr,u,v,ord⟩ := joint
  obtain ⟨i,e,_⟩ := distance_mean hb (heat μ) (heat ν) measurable_fst measurable_snd u v le ord
  exact ⟨p,fun w => gap w.1 w.2,pr,u,v,i,e.trans_le small,ae_of_all _ fun _ => min_le_right _ _⟩

def boundaryCostFactor (b k L A : ℝ) :=
  2 * |A| * (priceH b k + 1 + 1) * (1 + L + L) ^ (1/2:ℝ)

set_option maxHeartbeats 1500000 in
theorem boundary_transport_bound (hb : b ∈ Ioc (0:ℝ) 1)
    (heat : ∀ ξ, heatRead K b ξ) (hl : 0 < L)
    (hu : moment μ 128 ≤ L) (hv : moment ν 128 ≤ L)
    (hd : 0 < d) (transport : boundaryTransport K k b d μ ν)
    (mf : Measurable f) (norm : CombinedBound V (modulus Y cost (1/8)) f A) :
    |act (full K k b) (restoreZero 0 f) μ - act (full K k b) (restoreZero 0 f) ν| ≤
      boundaryCostFactor b k L A * d ^ (1/8:ℝ) := by
  obtain ⟨N,S,hn,hs,sum,dom,osc⟩ := norm
  obtain ⟨p,c,pr,u,v,ic,ec,cmp⟩ := transport
  have i (x : FM) : Integrable (restoreZero 0 f) (full K k b x) :=
    ((wide_integrable hb.1 x (heat x) k).const_mul N).mono'
      (restore_meas mf).aestronglyMeasurable (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs]
        exact restore_size dom y)
  have ma := restore_meas mf
  let J := fun w : FM × FM => |restoreZero 0 f w.1 - restoreZero 0 f w.2|
  have ix := i μ
  have iy := i ν
  rw [← u,integrable_map_measure ma.aestronglyMeasurable measurable_fst.aemeasurable] at ix
  rw [← v,integrable_map_measure ma.aestronglyMeasurable measurable_snd.aemeasurable] at iy
  have av : |act (full K k b) (restoreZero 0 f) μ - act (full K k b) (restoreZero 0 f) ν| ≤
      ∫ w, J w ∂p := by
    rw [act,act,← u,← v,integral_map measurable_fst.aemeasurable ma.aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable ma.aestronglyMeasurable]
    change |(∫ w, (restoreZero 0 f ∘ Prod.fst) w ∂p) -
      ∫ w, (restoreZero 0 f ∘ Prod.snd) w ∂p| ≤ _
    rw [← integral_sub ix iy]
    exact abs_integral_le_integral_abs
  obtain ⟨ih,eh⟩ := height_mean hb (heat μ) (heat ν) measurable_fst measurable_snd u v
  have crude (x y : FM) :
      |restoreZero 0 f x - restoreZero 0 f y| ≤ 2*N * loadPair x y ^ (1/2:ℝ) := by
    have a := wide_sqrt x (load_one x y) (by unfold loadPair; linarith [tail_nonneg y 128])
    have c := wide_sqrt y (load_one x y) (by unfold loadPair; linarith [tail_nonneg x 128])
    refine (abs_sub _ _).trans ?_
    rw [two_mul,add_mul]
    exact add_le_add ((restore_size dom x).trans (mul_le_mul_of_nonneg_left a hn))
      ((restore_size dom y).trans (mul_le_mul_of_nonneg_left c hn))
  have ph : 0 ≤ priceH b k := by
    unfold priceH
    have bp := hb.1
    positivity
  have hh : 0 < 1 + L + L := by positivity
  have bound : (∫ w : FM × FM, loadPair w.1 w.2 ∂p) ≤ priceH b k * (1+L+L) :=
    eh.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hu) hv) ph)
  have nc : ∀ᵐ w ∂p, 0 ≤ c w := cmp.mono fun _ h =>
    (le_min zero_le_one (tail_nonneg _ _)).trans h
  rw [boundaryCostFactor,mul_assoc (2 * |A| * (priceH b k + 1 + 1))]
  refine av.trans (mean_eighth (X := fun w : FM × FM => loadPair w.1 w.2)
    (Y := c) (A := J) (B := priceH b k) (C := 1)
    hh hd (by positivity) ih ic (ix.sub iy).abs
    (ae_of_all _ fun _ => zero_le_one.trans (load_one _ _)) nc bound
    (by rw [one_mul]; exact ec) ?_)
  filter_upwards [cmp,nc] with w hw nw
  have n : 0 ≤ loadPair w.1 w.2 := zero_le_one.trans (load_one _ _)
  have n' : 0 ≤ loadPair w.1 w.2 ^ (1/2:ℝ) := Real.rpow_nonneg n _
  rw [← mul_assoc]
  rcases le_total (gap w.1 w.2) 1 with small|large
  · rw [min_eq_right small] at hw
    have sa : S ≤ 2 * |A| := by linarith [le_abs_self A, abs_nonneg A]
    have upper : |restoreZero 0 f w.1 - restoreZero 0 f w.2| ≤
        S * loadPair w.1 w.2 ^ (1/2:ℝ) * gap w.1 w.2 ^ (1/8:ℝ) :=
      restore_osc osc w.1 w.2
    exact upper.trans (mul_le_mul (mul_le_mul_of_nonneg_right sa n')
      (Real.rpow_le_rpow (tail_nonneg _ _) hw (by norm_num))
      (Real.rpow_nonneg (tail_nonneg _ _) _) (by positivity))
  rw [min_eq_left large] at hw
  have na : 2 * N ≤ 2 * |A| := by linarith [le_abs_self A]
  exact (crude w.1 w.2).trans ((mul_le_mul_of_nonneg_right na n').trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hw (by norm_num))))

theorem boundary_transport_tolerance (b k L A : ℝ) {ε : ℝ} (ep : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ boundaryCostFactor b k L A * d ^ (1/8:ℝ) ≤ ε := by
  let H := boundaryCostFactor b k L A
  let t := ε / (|H|+1)
  have tp : 0 < t := by unfold t; positivity
  refine ⟨t^8,pow_pos tp _,?_⟩
  rw [← Real.rpow_natCast_mul tp.le]
  norm_num
  change H * t ≤ ε
  exact (mul_le_mul_of_nonneg_right ((le_abs_self H).trans
    (le_add_of_nonneg_right zero_le_one)) tp.le).trans_eq
      (mul_div_cancel₀ _ (by positivity : |H|+1 ≠ 0))

end Unified.Local17.Physical
end

#check @Unified.Local17.Physical.boundary_transport_of_good_set
#print axioms Unified.Local17.Physical.boundary_transport_of_good_set
#check @Unified.Local17.Physical.boundary_transport_of_order
#print axioms Unified.Local17.Physical.boundary_transport_of_order
#check @Unified.Local17.Physical.boundary_transport_bound
#print axioms Unified.Local17.Physical.boundary_transport_bound
#check @Unified.Local17.Physical.boundary_transport_tolerance
#print axioms Unified.Local17.Physical.boundary_transport_tolerance
