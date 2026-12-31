import Joint.Average
open MeasureTheory Filter Set Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Weighted
/- Scalar adaptation of the dyadic mesh argument of Unified.MildMesh and
Unified.MildDynamic at e8d177135da2a5168d40b44fb9b97981a599731e.
The integrator on the limit space has no associated measure-valued path. -/
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {J : Test → Ω → ℝ}
    {M : Ω → ℝ≥0 → ℝ} {f : ℝ →ᵇ ℝ} {a b c T : ℝ≥0} {δ : ℝ}

structure ScalarBlocks (P : Measure Ω) (J : Test → Ω → ℝ)
    (f : ℝ →ᵇ ℝ) (M : Ω → ℝ≥0 → ℝ) : Prop where
  add : ∀ {g h}, Good g → Good h → J (g + h) =ᵐ[P] J g + J h
  limit : ∀ {g : ℕ → Test} {h : Test} {B : ℝ}, (∀ n, Measurable (g n)) →
    (∀ n z, ‖g n z‖ ≤ B) → Good h →
    (∀ z, Tendsto (fun n => g n z) atTop (𝓝 (h z))) →
    TendstoInMeasure P (fun n => J (g n)) atTop (J h)
  increment : ∀ {s t : ℝ≥0}, s ≤ t → ∀ d : ℝ,
    ∀ᵐ ω ∂P, J (block s t (fun x => d*f x)) ω = d*(M ω t - M ω s)

def Grid (P : Measure Ω) (J : Test → Ω → ℝ) (f : ℝ →ᵇ ℝ)
    (M : Ω → ℝ≥0 → ℝ) (T a b : ℝ≥0) (δ : ℝ) : Prop :=
  ∃ g : Test, Good g ∧ (∀ z, z.1 ∉ Ioc a b → g z = 0) ∧
    (∀ z, z.1 ∈ Ioc a b → ∃ l : ℝ≥0, a ≤ l ∧ l ≤ z.1 ∧
      (z.1:ℝ) - l ≤ δ ∧ g z = ramp T f l z.2) ∧
    ∀ᵐ ω ∂P, ∃ d : ℝ → ℝ, IntegrableOn d (Ioc (a:ℝ) b) volume ∧
      ((T:ℝ)-b)*M ω b = ((T:ℝ)-a)*M ω a - (∫ s in Ioc (a:ℝ) b, d s) + J g ω ∧
      ∀ s ∈ Ioc (a:ℝ) (b:ℝ), ∃ r : ℝ≥0, r ≤ b ∧ s ≤ (r:ℝ) ∧
        (r:ℝ) - s ≤ δ ∧ d s = M ω r

theorem single_grid (op : ScalarBlocks P J f M) (hab : a ≤ b) (hd : (b:ℝ)-a ≤ δ) :
    Grid P J f M T a b δ := by
  let D := (T:ℝ)-a
  refine ⟨block a b (fun x => D*f x),?_,fun z hz => indicator_of_notMem hz _,?_,?_⟩
  · refine ⟨?_,‖D‖ * ‖f‖,fun z => ?_⟩
    · have e : block a b (fun x => D*f x) =
          (Prod.fst ⁻¹' Ioc a b).indicator (fun z : ℝ≥0 × ℝ => D*f z.2) := by
        ext z
        by_cases h : z.1 ∈ Ioc a b <;> simp [block,h]
      rw [e]
      exact (measurable_const.mul (f.continuous.measurable.comp measurable_snd)).indicator
        (measurable_fst measurableSet_Ioc)
    · by_cases h : z.1 ∈ Ioc a b
      · rw [block,indicator_of_mem h,norm_mul]
        exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)
      · rw [block,indicator_of_notMem h,norm_zero]
        positivity
  · intro z hz
    exact ⟨a,le_rfl,hz.1.le,(sub_le_sub (NNReal.coe_le_coe.mpr hz.2) le_rfl).trans hd,indicator_of_mem hz _⟩
  filter_upwards [op.increment hab D] with ω hw
  refine ⟨fun _ => M ω b,integrableOn_const measure_Ioc_lt_top.ne,?_,fun s hs =>
    ⟨b,le_rfl,hs.2,(sub_le_sub le_rfl hs.1.le).trans hd,rfl⟩⟩
  rw [setIntegral_const,Real.volume_real_Ioc_of_le (NNReal.coe_le_coe.mpr hab),smul_eq_mul,hw]
  unfold D
  ring

theorem join_grid (op : ScalarBlocks P J f M) (hab : a ≤ b) (hbc : b ≤ c)
    (hl : Grid P J f M T a b δ) (hr : Grid P J f M T b c δ) :
    Grid P J f M T a c δ := by
  obtain ⟨f,hf,of',if',lf⟩ := hl
  obtain ⟨g,hg,og,ig,lg⟩ := hr
  refine ⟨f+g,hf.add hg,?_,?_,?_⟩
  · intro z hz
    rw [← Ioc_union_Ioc_eq_Ioc hab hbc,mem_union,not_or] at hz
    simp [of' z hz.1,og z hz.2]
  · intro z hz
    rw [← Ioc_union_Ioc_eq_Ioc hab hbc] at hz
    rcases hz with h|h
    · obtain ⟨l,h1,h2,h3,h4⟩ := if' z h
      exact ⟨l,h1,h2,h3,by simp [h4,og z (fun k => h.2.not_gt k.1)]⟩
    · obtain ⟨l,h1,h2,h3,h4⟩ := ig z h
      exact ⟨l,hab.trans h1,h2,h3,by simp [h4,of' z (fun k => h.1.not_ge k.2)]⟩
  filter_upwards [lf,lg,op.add hf hg] with ω hw hv hadd
  obtain ⟨d,hd,ed,rd⟩ := hw
  obtain ⟨e,he,ee,re⟩ := hv
  let q := fun s : ℝ => if s ≤ b then d s else e s
  have hl' : EqOn q d (Ioc (a:ℝ) b) := fun _ h => ite_eq_left h.2
  have hr' : EqOn q e (Ioc (b:ℝ) c) := fun _ h => ite_eq_right h.1.not_ge
  have hq := (integrableOn_congr_fun hl' measurableSet_Ioc).mpr hd
  have hq' := (integrableOn_congr_fun hr' measurableSet_Ioc).mpr he
  have hu := Ioc_union_Ioc_eq_Ioc (NNReal.coe_le_coe.mpr hab) (NNReal.coe_le_coe.mpr hbc)
  refine ⟨q,hu ▸ hq.union hq',?_,?_⟩
  · rw [← hu,setIntegral_union (s := Ioc (a:ℝ) b) (t := Ioc (b:ℝ) c) (disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx.2)
      measurableSet_Ioc hq hq',setIntegral_congr_fun measurableSet_Ioc hl',
      setIntegral_congr_fun measurableSet_Ioc hr',hadd,Pi.add_apply,ee,ed]
    ring
  · intro s hs
    rw [← hu] at hs
    rcases hs with h|h
    · obtain ⟨r,h1,h2,h3,h4⟩ := rd s h
      exact ⟨r,h1.trans hbc,h2,h3,(hl' h).trans h4⟩
    · obtain ⟨r,h1,h2,h3,h4⟩ := re s h
      exact ⟨r,h1,h2,h3,(hr' h).trans h4⟩

theorem dyadic_grid (op : ScalarBlocks P J f M) (n : ℕ) (hab : a ≤ b) :
    Grid P J f M T a b (((b:ℝ)-a)*(1/2:ℝ)^n) := by
  induction n generalizing a b with
  | zero => exact single_grid op hab (by simp)
  | succ n ih =>
    let c := (a+b)/2
    have ha : a ≤ c := by unfold c; rw [le_div_iff₀ (by norm_num)]; rw [mul_two]; exact add_le_add le_rfl hab
    have hc : c ≤ b := by unfold c; rw [div_le_iff₀ (by norm_num)]; rw [mul_two]; exact add_le_add hab le_rfl
    refine join_grid op ha hc ?_ ?_
    · convert ih ha using 1
      unfold c
      push_cast
      ring
    · convert ih hc using 1
      unfold c
      push_cast
      ring

theorem grid_integral (op : ScalarBlocks P J f M)
    (hc : ∀ᵐ ω ∂P, IsCadlag (M ω)) (h0 : ∀ᵐ ω ∂P, M ω 0 = 0) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ => M ω s.toNNReal) (Ioc (0:ℝ) T) ∧
      (∫ s in Ioc (0:ℝ) T, M ω s.toNNReal) = J (onTime T (ramp T f)) ω := by
  let δ := fun n : ℕ => ((T:ℝ) - ((0:ℝ≥0):ℝ)) * (1/2:ℝ)^n
  have hd : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using (tendsto_const_nhds (x := (T:ℝ))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  choose g hg ho he hw using fun n => dyadic_grid (T:=T) op n (show (0:ℝ≥0) ≤ T from bot_le)
  have hb (n : ℕ) (z : ℝ≥0 × ℝ) : ‖g n z‖ ≤ (T:ℝ)*‖f‖ := by
    by_cases hz : z.1 ∈ Ioc 0 T
    · obtain ⟨l,_,hl,_,hx⟩ := he n z hz
      rw [hx,ramp,norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hl.trans hz.2)))]
      exact mul_le_mul (sub_le_self _ l.coe_nonneg) (f.norm_coe_le_norm _) (norm_nonneg _) T.coe_nonneg
    · rw [ho n z hz,norm_zero]
      positivity
  have hl (z : ℝ≥0 × ℝ) : Tendsto (fun n => g n z) atTop (𝓝 (onTime T (ramp T f) z)) := by
    by_cases hz : z.1 ∈ Ioc 0 T
    · choose l _ hle hδ hx using fun n => he n z hz
      have ht : Tendsto (fun n => (l n : ℝ)) atTop (𝓝 (z.1:ℝ)) := by
        have hd' := (tendsto_const_nhds (x := (z.1:ℝ))).sub hd
        rw [sub_zero] at hd'
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le hd' tendsto_const_nhds
          (fun n => sub_le_comm.mp (hδ n)) (fun n => hle n)
      rw [onTime,indicator_of_mem hz]
      simp_rw [hx]
      exact (ht.const_sub (T:ℝ)).mul_const (f z.2)
    · simp only [fun n => ho n z hz,onTime,indicator_of_notMem hz]
      exact tendsto_const_nhds
  have hgood : Good (onTime T (ramp T f)) := ⟨measurable_of_tendsto_metrizable (fun n => (hg n).1)
    (tendsto_pi_nhds.mpr hl),_,fun z => le_of_tendsto' (hl z).norm (fun n => hb n z)⟩
  obtain ⟨k,hk,hj⟩ := (op.limit (fun n => (hg n).1) hb hgood hl).exists_seq_tendsto_ae
  filter_upwards [hc,h0,hj,ae_all_iff.mpr hw] with ω hy hz hω ha
  choose d hi eq hr using ha
  let ν := volume.restrict (Ioc (0:ℝ) (T:ℝ))
  obtain ⟨L,hL⟩ := (isBounded_image_of_isCadlag_of_isCompact (hy.continuous_comp continuous_norm)
    (isCompact_Icc (a := 0) (b := T))).bddAbove
  have hbound (n : ℕ) : ∀ᵐ s ∂ν, ‖d n s‖ ≤ L := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    obtain ⟨r,h1,_,_,e⟩ := hr n s (by simpa using hs)
    rw [e]
    exact hL ⟨r,⟨bot_le,h1⟩,rfl⟩
  have ht : ∀ᵐ s ∂ν, Tendsto (fun n => d n s) atTop (𝓝 (M ω s.toNNReal)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    choose r _ hsr hδ e using fun n => hr n s (by simpa using hs)
    have hright : Tendsto r atTop (𝓝[≥] s.toNNReal) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp ?_,
        Eventually.of_forall fun n => Real.toNNReal_le_iff_le_coe.mpr (hsr n)⟩
      rw [Real.coe_toNNReal _ hs.1.le]
      have hh := (tendsto_const_nhds (x := s)).add hd
      rw [add_zero] at hh
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh hsr
        (fun n => by simpa [add_comm,δ] using sub_le_iff_le_add.mp (hδ n))
    exact ((continuousWithinAt_Ioi_iff_Ici.mp (hy.isRightContinuous _)).tendsto.comp hright).congr
      fun n => (e n).symm
  have hm (n : ℕ) : AEStronglyMeasurable (d n) ν := by simpa [ν] using (hi n).aestronglyMeasurable
  have hl' : Integrable (fun _ => L) ν := integrableOn_const measure_Ioc_lt_top.ne
  refine ⟨hl'.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm ht) ?_,?_⟩
  · filter_upwards [ht,ae_all_iff.mpr hbound] with s hs h
    exact le_of_tendsto hs.norm (Eventually.of_forall h)
  · have h := tendsto_integral_of_dominated_convergence _ hm hl' hbound ht
    refine tendsto_nhds_unique ((h.comp hk.tendsto_atTop).congr fun n => ?_) hω
    have he' := eq (k n)
    simp only [hz,sub_self,zero_mul,mul_zero,zero_sub,NNReal.coe_zero] at he'
    simp only [Function.comp_def,ν]
    linarith

theorem ibp_of_blocks (op : ScalarBlocks P J f M)
    (hc : ∀ᵐ ω ∂P, IsCadlag (M ω)) (h0 : ∀ᵐ ω ∂P, M ω 0 = 0) :
    TimeIBP P (fun ω t => M ω t.toNNReal) (ramps J f) := by
  constructor
  · apply ae_all_iff.mpr
    intro n
    filter_upwards [grid_integral op hc h0 n] with ω h
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg n)]
    simpa using h.1
  · intro q hq
    filter_upwards [grid_integral op hc h0 (Real.toNNReal q)] with ω h
    rw [intervalIntegral.integral_of_le hq.le]
    simpa only [ramps, Real.coe_toNNReal _ hq.le] using h.2

section
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ω' : Type*} [MeasurableSpace Ω']
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace (E × ℝ)]

theorem averaged_of_blocks
    (X : ∀ n, Ω n → E) (Z : Ω' → E) (read : E → ℝ≥0 → ℝ → ℝ≥0)
    (μ : FiniteMeasure ℝ) (f g : ℝ →ᵇ ℝ) (hf : Gaussian.IsTest f) (hg : ⇑g = deriv (deriv f))
    (Y : ∀ n, Paths.Process (Ω n)) (L : Ω' → ℝ≥0 → ℝ)
    (Jn : ∀ n, Test → Ω n → ℝ) (I : Test → Ω' → ℝ)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (hop : ∀ n T, Operator (P n) (Y n) T (Jn n))
    (hy : ∀ n, ∀ᵐ ω ∂P n, IsCadlag (fun t => Y n t ω))
    (h0 : ∀ n, ∀ᵐ ω ∂P n, Gaussian.pair (Y n 0 ω) f =
      ∫ y, HeatStart.evolve μ (1 / (k n : ℝ)) y * f y)
    (hd : ∀ n, ∀ᵐ p ∂(P n).prod (volume.restrict (Ioi (0 : ℝ))),
      Measurable (read (X n p.1) p.2.toNNReal) ∧
      (Y n p.2.toNNReal p.1 : Measure ℝ) = Paths.densityMeasure (read (X n p.1) p.2.toNNReal))
    (hc : ∀ q : ℚ, 0 < (q : ℝ) →
      Continuous (fun e => ∫ t in (0 : ℝ)..q, driftResidual (pairing read f) (pairing read g) e t))
    (hi : ∀ᵐ ω ∂Q, ∀ N : ℕ, IntervalIntegrable
      (driftResidual (pairing read f) (pairing read g) (Z ω)) volume 0 N)
    (blocks : ScalarBlocks Q I f L) (cl : ∀ᵐ ω ∂Q, IsCadlag (L ω))
    (zl : ∀ᵐ ω ∂Q, L ω 0 = 0) (hl : RampLaws P Q X Z (fun n => ramps (Jn n) f) (ramps I f)) :
    ∀ᵐ ω ∂Q, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      pairing read f (Z ω) t = (∫ y, f y ∂μ) +
        1/2 * (∫ s in (0 : ℝ)..t, pairing read g (Z ω) s) + L ω t.toNNReal := by
  exact averaged_prelimit X Z read μ f g hf hg Y _ Jn _ k hk hop hy h0 hd hc hi
    (ibp_of_blocks blocks cl zl) hl
end
end SHEClosed.Weighted
