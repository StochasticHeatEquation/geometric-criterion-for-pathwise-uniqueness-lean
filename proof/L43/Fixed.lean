import L43.Carrier

/-! Picard construction for arbitrary predictable forcing, without a
measurability assumption on the choice of integral versions. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.BandClosure
open Unified.Stable Unified.Tail SheTheorem Unified.Conv Unified.Couple.Lip
open Unified.Theory10 Unified.Group16Stop Unified.LinearInputs16
open scoped Unified.Conv
set_option maxHeartbeats 900000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M : ℝ} (hm : 0 < M) {ε : ℕ → ℝ}
    {u v c : ℝ≥0 → Ω → ℝ → ℝ} {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {L : ℝ} (A : Heat) (hc : Multiplier F U c L)
    {G : Ω → ℝ × ℝ → ℝ}

variable {η : ℝ} {g : ScalarField Ω}

omit [IsProbabilityMeasure P] in
theorem energy_upper (u : ScalarField Ω) (hη : 0 < η) :
    energy P T η u ≤ energy P T 0 u := by
  apply lintegral_mono
  intro ω
  dsimp only
  rw [cost_eq,cost_eq,spaceTime_eq]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
  have hw : w η p ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) hp.1.le)
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by simpa [w] using hw : w η p ≤ w 0 p)) _

omit [IsProbabilityMeasure P] in
theorem energy_lower (u : ScalarField Ω) (hη : 0 < η) :
    energy P T 0 u ≤ ENNReal.ofReal (Real.exp (η*T)) * energy P T η u := by
  rw [LinearInputs16.energy,LinearInputs16.energy,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro ω
  simpa only [LinearInputs16.cost,w,zero_div,neg_zero,zero_mul,Real.exp_zero,one_mul] using
    cost_lower T (slice u ω) hη

omit [IsProbabilityMeasure P] in
theorem norm_congr (η : ℝ) (he : ∀ᵐ ω ∂P, slice u ω =ᵐ[Clock.spaceTime T] slice v ω) :
    normη P T η u = normη P T η v := by
  unfold normη LinearInputs16.energy
  exact congrArg (· ^ (1/2 : ℝ)) (lintegral_congr_ae (he.mono fun _ hw => cost_congr hw η))

theorem half_rate (a : ℝ≥0) (L : ℝ) : ∃ η : ℝ, 0 < η ∧ noiseRate a L η ≤ 1/2 := by
  have h : Tendsto (fun η => noiseRate a L η) atTop (𝓝 0) := by
    simpa only [noiseRate,mul_zero] using
      (tendsto_const_nhds (x := Real.sqrt coeff * Real.sqrt (a:ℝ) * L)).mul
        (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4))
  exact ((eventually_gt_atTop 0).and (h.eventually
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).exists

include hc in
omit [IsProbabilityMeasure P] in
theorem step_sub (B : Integral P F T) (hf : FieldL2 P F T u) (hg : FieldL2 P F T v)
    (g : ScalarField Ω) :
    ∀ᵐ ω ∂P, slice ((g + Past.field B A c u) - (g + Past.field B A c v)) ω
      =ᵐ[Clock.spaceTime T] slice (Past.field B A c (u-v)) ω := by
  have hs := B.sub _ _ (hf.drive_input A hc) (hg.drive_input A hc)
  rw [← drive_sub A T c u v] at hs
  filter_upwards [hs,Past.field_eq B A c u hc hf,Past.field_eq B A c v hc hg,
    Past.field_eq B A c (u-v) hc (hf.sub hg)] with ω he hu' hv' hw
  rw [he] at hw
  have hl := Lp.coeFn_sub (B.vector (drive A T c u) T ω) (B.vector (drive A T c v) T ω)
  filter_upwards [hu',hv',hw,hl.filter_mono (ae_mono (time_le T))] with p h1 h2 h3 h4
  rw [add_sub_add_left_eq_sub]
  change slice (Past.field B A c u) ω p - slice (Past.field B A c v) ω p = _
  rw [h1,h2,h3,h4]
  rfl

include hc in
omit [IsProbabilityMeasure P] in
theorem step_half (B : Integral P F T) (hη : 0 < η) (hr : noiseRate B.a L η ≤ 1/2)
    (hf : FieldL2 P F T u) (hg : FieldL2 P F T v)
    (hd : energy P T η (u-v) ≠ ∞) (g : ScalarField Ω) :
    normη P T η ((g + Past.field B A c u) - (g + Past.field B A c v)) ≤
      ENNReal.ofReal (1/2) * normη P T η (u-v) := by
  rw [norm_congr η (step_sub A hc B hf hg g)]
  exact (noise_norm B A hc (hf.sub hg) hη hd).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal hr) _)

include hc in
theorem fixed (B : Integral P F T) (ha : ScalarAdapted B)
    (hη : 0 < η) (hr : noiseRate B.a L η ≤ 1/2)
    (hp : PredictableField F g) (hf : energy P T 0 g ≠ ∞) :
    ∃ u : ScalarField Ω, FieldL2 P F T u ∧ energy P T 0 u ≠ ∞ ∧
      AtTime B A c u (slice g) := by
  let C := carrier P F T η
  have hrep (x : C) : ∃ u : ScalarField Ω, PredictableField F u ∧
      ⇑x.val =ᵐ[P.prod (Clock.spaceTime T)] scaled η u := x.property
  choose H ph rh using hrep
  have fin (x : C) := rep_finite (ph x) (rh x)
  have mem (x : C) := energy_field (ph x) hη (fin x)
  let Y := fun x : C => g + Past.field B A c (H x)
  have py (x : C) : PredictableField F (Y x) :=
    Measurable.add hp (Past.field_pred B A c (H x) hc (mem x) ha)
  have fy (x : C) : energy P T η (Y x) ≠ ∞ := by
    have hx := noise_norm B A hc (mem x) hη (fin x)
    have hg := ne_top_of_le_ne_top hf (energy_upper g hη)
    have hh := (norm_add (P := P) hp (Past.field_pred B A c (H x) hc (mem x) ha) T η).trans
      (add_le_add le_rfl hx)
    rw [← norm_square]
    exact ENNReal.pow_ne_top (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.rpow_ne_top_of_nonneg (by norm_num) hg,ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (fin x))⟩) hh)
  choose Z hz using fun x => rep_exists (py x) (fy x)
  let f : C → C := fun x => ⟨Z x,Y x,py x,hz x⟩
  have hs : ContractingWith (1/2) f := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have d := rep_sub (rh x) (rh y)
    have hd := rep_finite (sub_pred (ph x) (ph y)) d
    have he := step_half A hc B hη hr (mem x) (mem y) hd g
    rw [← rep_norm (sub_pred (py x) (py y)) (rep_sub (hz x) (hz y)),
      ← rep_norm (sub_pred (ph x) (ph y)) d] at he
    have h := ENNReal.toReal_mono (by finiteness) he
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num),toReal_eNorm,toReal_eNorm] at h
    change dist (Z x) (Z y) ≤ _ * dist x.val y.val
    rw [dist_eq_norm,dist_eq_norm]
    simpa using h
  let : CompleteSpace C := (closed P F T η).completeSpace_coe
  let : Nonempty C := ⟨⟨0,zero_mem P F T η⟩⟩
  let x := ContractingWith.fixedPoint f hs
  have he : Z x = x.val := congrArg Subtype.val (show f x = x from hs.fixedPoint_isFixedPt)
  refine ⟨H x,mem x,ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (fin x))
    (energy_lower (H x) hη),?_⟩
  filter_upwards [sub_rep (rh x) (hz x) he.symm,Past.field_eq B A c (H x) hc (mem x)]
    with ω h1 h2
  filter_upwards [h1,h2] with p h3 h4
  rw [h3]
  exact congrArg (slice g ω p + ·) h4

end Unified.Theory11.BandClosure

#print axioms Unified.Theory11.BandClosure.fixed
