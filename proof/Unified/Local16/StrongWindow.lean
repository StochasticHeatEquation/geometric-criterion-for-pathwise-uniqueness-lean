import Unified.Local16.StrongKernel
import Mathlib.Topology.EMetricSpace.Pi

/- The time step is chosen before the probability space and both starts.
The old part of the clock is estimated with the full heat radius. Only
the most recent part pays the small coefficient used in absorption. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace Unified.Local16.Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
local instance Window_nonempty : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩

open ClockRoot
open SHEClosed.Actual (amplitude amplitude_pred)
open scoped Unified.Conv
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {T R B h : ℝ≥0} {a γ : ℝ} {b : Fixed a}
    {d : Driver P F a} {u v : Paths.Field Ω} {ξ η : Ω → State}

theorem init_meas (T : ℝ≥0) : Measurable (Conv.init T) := by
  let K : Kernel State ℝ := ⟨fun μ => μ.toMeasure,measurable_subtypeVal⟩
  have hc : Continuous (Conv.atom T 0) :=
    (Conv.continuous_atom T).comp ((continuous_const (y:=(0:ℝ≥0))).prodMk continuous_id)
  exact (hc.stronglyMeasurable.integral_kernel (κ:=K)).measurable

omit m in
theorem lag_bound (b : Fixed a) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (ω : Ω) (z : ℝ × ℝ) {l : ℝ≥0} (hz : (T:ℝ) - (z.1.toNNReal:ℝ) ≤ l) :
    ‖b.diff γ T u v z.1.toNNReal ω z.2‖ ≤
      (b.lip γ * radius l) * ‖(realField u ω - realField v ω) z‖ := by
  simp only [Fixed.diff,Pi.sub_apply,Conv.integrand,Real.rpow_one,← sub_smul,norm_smul,
    realField,Real.norm_eq_abs]
  have hξ := b.pos
  have hpos : 0 ≤ b.lip γ := by unfold Fixed.lip; positivity
  refine (mul_le_mul (amplitude_lip b hg hg' _ _ _) (atom_lag hz _) (norm_nonneg _)
    (mul_nonneg hpos (abs_nonneg _))).trans_eq ?_
  ring

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem split_clock (b : Fixed a) (ha : 1 ≤ a) (ha' : a ≤ 2)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hTB : T ≤ B) (hRT : R ≤ T) (hl : T ≤ R+h)
    (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField F.predictable v) (ω : Ω) :
    Tail.clock a 0 T (b.diff γ T u v) ω ^ (1/a:ℝ) ≤
      b.coeff γ B B * gap u v R ω + b.coeff γ B h * gap u v T ω := by
  have hp : 0 < a := zero_lt_one.trans_le ha
  let f := fun z : ℝ × ℝ => b.diff γ T u v z.1.toNNReal ω z.2
  let g := realField u ω - realField v ω
  let S : Set (ℝ × ℝ) := Prod.fst ⁻¹' Ioc (0:ℝ) (R:ℝ)
  let L := (Clock.spaceTime T).restrict (b.box B)
  have hs : MeasurableSet S := measurableSet_Ioc.preimage measurable_fst
  have p := diff_pred b γ T hu hv
  have mf : Measurable f :=
    p.meas.comp (f := fun z : ℝ × ℝ => (ω,z)) (measurable_const.prodMk measurable_id)
  have eq (k : ℝ × ℝ → Conv.Space) (mk : Measurable k) :
      eLpNorm k (ENNReal.ofReal a) L =
      (∫⁻ z, ‖k z‖ₑ ^ a ∂L) ^ (1/a:ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top mk.aestronglyMeasurable,ENNReal.toReal_ofReal hp.le]
  have h1 : eLpNorm (S.indicator f) (ENNReal.ofReal a) L ≤
      b.coeff γ B B * gap u v R ω := by
    rw [eq _ (mf.indicator hs)]
    have hgr : eLpNorm (S.indicator g) 2 (Clock.spaceTime T) = gap u v R ω := by
      have hsub : S ⊆ Prod.fst ⁻¹' Ioc (0:ℝ) (T:ℝ) :=
        preimage_mono (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hRT))
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,gap,
        Conv.spaceTime_eq,Conv.spaceTime_eq,Measure.restrict_restrict hs,inter_eq_left.mpr hsub]
    rw [← hgr]
    refine norm_on_box b hp ha' (g:=S.indicator g) (C:=b.lip γ * radius B)
      (T:=T) (mf.indicator hs) ?_ B
    filter_upwards with z
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz,indicator_of_mem hz]
      exact lag_bound b hg hg' ω z ((sub_le_self _ z.1.toNNReal.coe_nonneg).trans
        (NNReal.coe_le_coe.mpr hTB))
    · simp [hz]
  have h2 : eLpNorm (Sᶜ.indicator f) (ENNReal.ofReal a) L ≤
      b.coeff γ B h * gap u v T ω := by
    rw [eq _ (mf.indicator hs.compl)]
    refine norm_on_box b hp ha' (g:=g) (C:=b.lip γ * radius h)
      (T:=T) (mf.indicator hs.compl) ?_ B
    rw [Conv.spaceTime_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with z hz
    by_cases hzs : z ∈ S
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hzs),norm_zero]
      have hξ := b.pos
      unfold Fixed.lip radius
      positivity
    have hz' : z.1 ∈ Ioc (0:ℝ) (T:ℝ) := hz
    have hzR : (R:ℝ) < z.1 := lt_of_not_ge (fun hle => hzs ⟨hz'.1,hle⟩)
    rw [indicator_of_mem (show z ∈ Sᶜ from hzs)]
    apply lag_bound b hg hg'
    rw [Real.coe_toNNReal _ hz'.1.le]
    have hl' : (T:ℝ) ≤ (R:ℝ) + h := hl
    linarith
  have he := Tail.prod_clock p a 0 T ω
  rw [NNReal.coe_zero] at he
  rw [he]
  change (∫⁻ z : ℝ × ℝ, ‖b.diff γ T u v z.1.toNNReal ω z.2‖ₑ ^ a ∂Clock.spaceTime T) ^
    (1/a:ℝ) ≤ _
  rw [on_box b hp hTB,← eq f mf]
  have hh : 1 ≤ ENNReal.ofReal a := by simpa using ENNReal.ofReal_le_ofReal ha
  calc
    _ = eLpNorm (S.indicator f + Sᶜ.indicator f) (ENNReal.ofReal a) L := by
      congr 1
      funext z
      by_cases hz : z ∈ S <;> simp [hz]
    _ ≤ _ := (eLpNorm_add_le hh).trans (add_le_add h1 h2)

/-- A random start. The only quantitative path input is the finite
first moment of the norm on every deterministic strip. -/
structure Window (d : Driver P F a) (b : Fixed a) (γ : ℝ) (ξ : Ω → State)
    (u : Paths.Field Ω) : Prop where
  init : Measurable ξ
  pred : Paths.PredictableField F.predictable u
  finite : ∀ T, (∫⁻ ω, eLpNorm (realField u ω) 2 (Clock.spaceTime T) ∂P) ≠ ∞
  mild : ∀ T, ∃ M, d.Integral Conv.basis T (Conv.integrand T 1 (amplitude b.scheme γ u)) M ∧
    ∀ᵐ ω ∂P, Conv.Represents T (ξ ω) u M ω

theorem window_of_path {X : Paths.Process Ω} {μ : State}
    (x : SchemePath d b.scheme γ μ X u) : Window d b γ (fun _ => μ) u := by
  have h := (path_equation x).1
  have e := (regularized_bounds x (le_refl μ.mass)).1.energy
  refine ⟨measurable_const,(path_equation x).2.1.predictable,?_,fun T => (original h T).2.2⟩
  intro T
  have he := (ENNReal.add_ne_top.mp (ne_top_of_le_ne_top (e.finite T) (e.bound T))).1
  simpa only [RegularizedBounds.physicalNorm,← RegularizedBounds.window] using he

omit m in
theorem physical_gap {ω : Ω} {M N : ℝ≥0 → Ω → Conv.Space}
    (hm : Conv.Represents T (ξ ω) u M ω) (hn : Conv.Represents T (η ω) v N ω) :
    ‖(Conv.init T (ξ ω) + M T ω) - (Conv.init T (η ω) + N T ω)‖ₑ = gap u v T ω := by
  have he := (Lp.coeFn_sub (Conv.init T (ξ ω) + M T ω)
    (Conv.init T (η ω) + N T ω)).trans (hm.2.1.symm.sub hn.2.1.symm)
  rw [Lp.eNorm_def,eLpNorm_congr_ae he,gap,Conv.spaceTime_eq]
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict
    (measurableSet_Ioc.preimage measurable_fst).nullMeasurableSet]
  congr 1
  funext z
  simp only [Conv.field,realField,Pi.sub_apply,Set.indicator]
  split_ifs <;> simp

theorem gap_integrable (x : Window d b γ ξ u) (y : Window d b γ η v) (T : ℝ≥0) :
    AEMeasurable (gap u v T) P ∧ (∫⁻ ω, gap u v T ω ∂P) ≠ ∞ := by
  constructor
  · obtain ⟨M,j,jr⟩ := x.mild T
    obtain ⟨N,k,kr⟩ := y.mild T
    have mm := ((init_meas T).comp x.init).add (((adapted j) T).mono (F.le T) le_rfl)
    have mn := ((init_meas T).comp y.init).add (((adapted k) T).mono (F.le T) le_rfl)
    refine (mm.sub mn).eNorm.aemeasurable.congr ?_
    filter_upwards [jr,kr] with w hw hw' using physical_gap hw hw'
  · have hm : Measurable (fun w => eLpNorm (realField u w) 2 (Clock.spaceTime T)) := by
      simp_rw [norm_two x.pred]
      exact ((accrued_past x.pred 2 T).mono (F.le T) le_rfl).pow_const _
    apply ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨x.finite T,y.finite T⟩)
    rw [← lintegral_add_left hm]
    exact lintegral_mono fun _ => eLpNorm_sub_le (by norm_num)

theorem gap_recurrence (x : Window d b γ ξ u) (y : Window d b γ η v)
    (ha : 1 ≤ a) (ha' : a ≤ 2) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hTB : T ≤ B) (hRT : R ≤ T) (hl : T ≤ R+h) :
    (∫⁻ ω, gap u v T ω ∂P) ≤
    (∫⁻ ω, edist (Conv.init T (ξ ω)) (Conv.init T (η ω)) ∂P) +
      factor a * b.coeff γ B B * (∫⁻ ω, gap u v R ω ∂P) +
      factor a * b.coeff γ B h * (∫⁻ ω, gap u v T ω ∂P) := by
  obtain ⟨M,j,jr⟩ := x.mild T
  obtain ⟨N,k,kr⟩ := y.mild T
  have hp := diff_pred b γ T x.pred y.pred
  have hpos : 0 < a := zero_lt_one.trans_le ha
  have hc := split_clock b ha ha' hg hg' hTB hRT hl x.pred y.pred
  obtain ⟨mR,fR⟩ := gap_integrable x y R
  obtain ⟨mT,fT⟩ := gap_integrable x y T
  have gf : ∀ᵐ ω ∂P, Tail.clock a 0 T (b.diff γ T u v) ω ≠ ∞ := by
    filter_upwards [ae_lt_top' mR fR,ae_lt_top' mT fT] with ω hr ht
    intro he
    have h0 := hc ω
    rw [he,ENNReal.top_rpow_of_pos (by positivity)] at h0
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (coeff_fin b hpos ha' γ B B) hr.ne,
       ENNReal.mul_ne_top (coeff_fin b hpos ha' γ B h) ht.ne⟩ (top_le_iff.mp h0)
  have hs := first_moment hp (integral_sub j k hp gf)
  have he : (∫⁻ ω, ‖(M-N) T ω‖ₑ ∂P) ≤
      factor a * b.coeff γ B B * (∫⁻ ω, gap u v R ω ∂P) +
      factor a * b.coeff γ B h * (∫⁻ ω, gap u v T ω ∂P) := by
    refine hs.trans ((mul_le_mul_right (lintegral_mono hc) (factor a)).trans_eq ?_)
    rw [lintegral_add_left' (mR.const_mul _),lintegral_const_mul'' _ mR,
      lintegral_const_mul'' _ mT,mul_add,← mul_assoc,← mul_assoc]
  rw [add_assoc]
  refine le_trans ?_ (add_le_add le_rfl he)
  have hm : Measurable (fun ω => ‖(M-N) T ω‖ₑ) :=
    ((((adapted j).sub (adapted k)) T).mono (F.le T) le_rfl).eNorm
  rw [← lintegral_add_right _ hm]
  apply lintegral_mono_ae
  filter_upwards [jr,kr] with ω hj hk
  rw [← physical_gap hj hk,eDist_eq_eNorm_sub,
    add_sub_add_comm]
  exact eNorm_add_le _ _

theorem absorb_clock {x c y : ℝ≥0∞} (hx : x ≠ ∞) (hc : c < 1)
    (he : x ≤ y + c * x) : x ≤ (1-c)⁻¹ * y := by
  rw [← ENNReal.mul_le_iff_le_inv (tsub_pos_of_lt hc).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self),
    ENNReal.sub_mul (fun _ _ => hx),one_mul]
  exact tsub_le_iff_right.mpr he

def heatGrid (B h : ℝ≥0) (n : ℕ) (μ : State) : Fin (n+1) → Conv.Space :=
  fun i => Conv.init (min B (i.val*h)) μ

theorem heatGrid_meas (B h : ℝ≥0) (n : ℕ) : Measurable (heatGrid B h n) :=
  measurable_pi_iff.mpr fun _ => init_meas _

def amp (p c : ℝ≥0∞) : ℕ → ℝ≥0∞
  | 0 => 0
  | n+1 => (1-c)⁻¹ * (1 + p * amp p c n)

theorem amp_fin {p c : ℝ≥0∞} (hp : p ≠ ∞) (hc : c < 1) (n : ℕ) :
    amp p c n ≠ ∞ := by
  induction n with
  | zero => simp [amp]
  | succ n ih =>
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hc).ne')
      (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,ENNReal.mul_ne_top hp ih⟩)

theorem window_comparison (x : Window d b γ ξ u) (y : Window d b γ η v)
    (ha : 1 ≤ a) (ha' : a ≤ 2) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hs : factor a * b.coeff γ B h < 1) {N : ℕ} (hn : B ≤ N*h) :
    (∫⁻ w, gap u v B w ∂P) ≤
      amp (factor a * b.coeff γ B B) (factor a * b.coeff γ B h) N *
        ∫⁻ w, edist (heatGrid B h N (ξ w)) (heatGrid B h N (η w)) ∂P := by
  let t (n : ℕ) := min B (n*h)
  let p := factor a * b.coeff γ B B
  let c := factor a * b.coeff γ B h
  let A := ∫⁻ w, edist (heatGrid B h N (ξ w)) (heatGrid B h N (η w)) ∂P
  have step (n : ℕ) (hi : n ≤ N) : (∫⁻ w, gap u v (t n) w ∂P) ≤ amp p c n * A := by
    induction n with
    | zero => simp [amp,gap,t,Clock.spaceTime]
    | succ n ih =>
      have hl : t (n+1) ≤ t n + h := by
        unfold t
        rw [Nat.cast_succ,add_mul,one_mul]
        rcases le_total B (n*h) with h1|h1
        · rw [min_eq_left h1]
          exact (min_le_left _ _).trans le_self_add
        · rw [min_eq_right h1]
          exact min_le_right _ _
      have hle : t n ≤ t (n+1) := min_le_min le_rfl
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ n)) (zero_le))
      have hb := gap_recurrence x y ha ha' hg hg' (min_le_left _ _) hle hl
      have hA : (∫⁻ w, edist (Conv.init (t (n+1)) (ξ w)) (Conv.init (t (n+1)) (η w)) ∂P) ≤ A :=
        lintegral_mono fun w => edist_le_pi_edist (heatGrid B h N (ξ w))
          (heatGrid B h N (η w)) ⟨n+1,Nat.lt_succ_of_le hi⟩
      refine (absorb_clock (gap_integrable x y _).2 hs hb).trans ?_
      have hstep : amp p c (n+1) * A = (1-c)⁻¹ * (A + p * (amp p c n * A)) := by
        rw [amp,mul_assoc,add_mul,one_mul,mul_assoc]
      rw [hstep]
      exact mul_le_mul_right (add_le_add hA (mul_le_mul_right (ih (Nat.le_of_succ_le hi)) p)) _
  simpa only [t,min_eq_left hn,p,c,A] using step N le_rfl

end Unified.Local16.Strong

#check @Unified.Local16.Strong.init_meas
#print axioms Unified.Local16.Strong.init_meas
#check @Unified.Local16.Strong.lag_bound
#print axioms Unified.Local16.Strong.lag_bound
#check @Unified.Local16.Strong.split_clock
#print axioms Unified.Local16.Strong.split_clock
#check @Unified.Local16.Strong.window_of_path
#print axioms Unified.Local16.Strong.window_of_path
#check @Unified.Local16.Strong.physical_gap
#print axioms Unified.Local16.Strong.physical_gap
#check @Unified.Local16.Strong.gap_integrable
#print axioms Unified.Local16.Strong.gap_integrable
#check @Unified.Local16.Strong.gap_recurrence
#print axioms Unified.Local16.Strong.gap_recurrence
#check @Unified.Local16.Strong.absorb_clock
#print axioms Unified.Local16.Strong.absorb_clock
#check @Unified.Local16.Strong.heatGrid_meas
#print axioms Unified.Local16.Strong.heatGrid_meas
#check @Unified.Local16.Strong.amp_fin
#print axioms Unified.Local16.Strong.amp_fin
#check @Unified.Local16.Strong.window_comparison
#print axioms Unified.Local16.Strong.window_comparison
