import Unified.LinearInputs16.WalshLine
import L13Subtract
import Unified.Theory10.DriftBound
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/- Conditional on the B115 ProjectedWhite object. Each projected read is
   required to use the given W. Only strong convergence of input-space
   projections is used below. No stochastic convergence is an input. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology Unified.Conv
namespace OrderChain.Gaussian
open Unified Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open Unified.LinearInputs16
set_option maxHeartbeats 900000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
  {T : ℝ≥0} {f g : ScalarField Ω} {G : Input Ω}
  [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {W : WhiteNoise P F} {B : Integral P F T} {Q : Spatial →L[ℝ] Spatial}

private lemma row_eq {s : ℝ} {ω : Ω} (hf : MemLp (f s.toNNReal ω) 2 volume) :
    spatialEnergy f ω s = ‖hf.toLp _‖ₑ ^ 2 := by
  rw [Lp.eNorm_toLp,lp_sq hf.aestronglyMeasurable]
  simp only [spatialEnergy,eNorm_pow]

private lemma path_eq (hf : FieldL2 P F T f) (ω : Ω) :
    pathEnergy f T ω = ∫⁻ p, ‖slice f ω p‖ₑ ^ 2 ∂Clock.spaceTime T := by
  rw [← WalshLine.window_cost hf]
  simp only [Tail.windowEnergy,pathEnergy,spatialEnergy,NNReal.coe_zero,eNorm_pow]

private lemma path_fin (hf : FieldL2 P F T f) : ∀ᵐ ω ∂P, pathEnergy f T ω ≠ ∞ := by
  filter_upwards [hf.mem] with ω hw
  rw [path_eq hf,← lp_sq hw.aestronglyMeasurable]
  exact ENNReal.pow_ne_top hw.eLpNorm_lt_top.ne

lemma residual_norm (h : ProjectedWhite B W Q) (x : Spatial) :
    ‖Q x - x‖ₑ ^ 2 ≤ ‖x‖ₑ ^ 2 := by
  have he : ⟪Q x,x⟫ = ‖Q x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,← h.symmetric (Q x) x,h.idempotent]
  rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [norm_sub_sq_real,he]
  nlinarith [sq_nonneg ‖Q x‖]

theorem projected_input (h : ProjectedWhite B W Q) (hf : FieldL2 P F T f) :
    ∃ g : ScalarField Ω, PredictableField F g ∧ Projects P T Q f g ∧
      ∃ (p : PredictableField F (timeWindow 0 T g))
        (l : LocallySquareIntegrable P (timeWindow 0 T g)),
        B.scalar f T =ᵐ[P] fun ω => Real.sqrt 2 * localIntegral W p l T ω := by
  obtain ⟨g,p,l,hg,he⟩ := h.scalar f hf
  refine ⟨timeWindow 0 T g,p,?_,?_⟩
  · filter_upwards [hg] with ω hw
    filter_upwards [hw,ae_restrict_mem measurableSet_Ioc] with s hs ht
    have ht' : s.toNNReal ∈ Ioc (0:ℝ≥0) T :=
      ⟨Real.toNNReal_pos.mpr ht.1,Real.toNNReal_le_iff_le_coe.mpr ht.2⟩
    have e : timeWindow 0 T g s.toNNReal ω = g s.toNNReal ω := by
      funext y
      simp [timeWindow,ht']
    rw [e]
    exact hs
  have e : timeWindow 0 T (timeWindow 0 T g) = timeWindow 0 T g := by
    funext s ω y
    by_cases ht : s ∈ Ioc (0:ℝ≥0) T <;> simp [timeWindow,ht]
  rw [e]
  exact ⟨p,l,he T le_rfl⟩

lemma input_error_le (h : ProjectedWhite B W Q) (hg : Projects P T Q f g) :
    ∀ᵐ ω ∂P, pathEnergy (g-f) T ω ≤ pathEnergy f T ω := by
  filter_upwards [hg] with ω hw
  apply lintegral_mono_ae
  filter_upwards [hw] with s hs
  obtain ⟨hf,hg,he⟩ := hs
  rw [row_eq (f:=g-f) (s:=s) (ω:=ω) (hg.sub hf),row_eq (f:=f) (s:=s) (ω:=ω) hf]
  change ‖(hg.sub hf).toLp _‖ₑ ^ 2 ≤ _
  rw [MemLp.toLp_sub hg hf,he]
  exact residual_norm h _

/-- Projected noise minus original noise for ONE fixed input.
    The integrals on the right are formed on their original filtration. -/
theorem scalar_error_le (h : ProjectedWhite B W Q) (hf : FieldL2 P F T f)
    (pg : PredictableField F g) (hg : Projects P T Q f g)
    (p : PredictableField F (timeWindow 0 T g))
    (l : LocallySquareIntegrable P (timeWindow 0 T g))
    (he : B.scalar f T =ᵐ[P] fun ω => Real.sqrt 2 * localIntegral W p l T ω) :
    (∫⁻ ω, ‖B.scalar f T ω - WalshLine.scalar W T f T ω‖ₑ ^ 2 ∂P) ≤
      2 * ∫⁻ ω, pathEnergy (g-f) T ω ∂P := by
  have pd := (sub_pred pg hf.pred).timeWindow 0 T
  have ld : LocallySquareIntegrable P (timeWindow 0 T (g-f)) := by
    apply Tail.scalar_window_local
    filter_upwards [input_error_le h hg,path_fin hf] with ω hw hω
    have hf' := ne_top_of_le_ne_top hω hw
    simpa only [Tail.windowEnergy,NNReal.coe_zero,pathEnergy,spatialEnergy,eNorm_pow] using hf'
  have ed : timeWindow 0 T (g-f) = timeWindow 0 T g - timeWindow 0 T f := by
    funext s ω y
    by_cases ht : s ∈ Ioc (0:ℝ≥0) T <;> simp [timeWindow,ht]
  have hs := OrderChain.Local.walsh_local_sub W p (hf.pred.timeWindow 0 T) pd ed
    l (WalshLine.local_window hf) ld T
  have hx := Unified.Gaussian.stopped_energy_le W pd ld (U := fun _ => 0) (V := fun _ => T)
    (isStoppingTime_const _ _) (isStoppingTime_const _ _) (fun _ => bot_le) T (fun _ => le_rfl)
  simp only [(localIntegral_spec W pd ld).2.1,Pi.zero_apply,mul_zero,sub_zero] at hx
  refine (le_of_eq (lintegral_congr_ae ?_)).trans (hx.trans (mul_le_mul_of_nonneg_left ?_ zero_le))
  · filter_upwards [he,hs] with ω hw hd
    rw [WalshLine.scalar_eq W hf,hw]
    dsimp only
    rw [← mul_sub,← hd]
    symm
    rw [← sq_abs,← Real.norm_eq_abs,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
  apply lintegral_mono
  intro ω
  refine tsub_le_self.trans (le_of_eq ?_)
  rw [← Tail.scalar_energy]
  refine (Tail.energy_window 0 T (g-f) ω).trans ?_
  simp only [Tail.windowEnergy,pathEnergy,spatialEnergy,NNReal.coe_zero,eNorm_pow]

variable {Bₙ : ℕ → Integral P F T} {Qₙ : ℕ → Spatial →L[ℝ] Spatial}
    {gₙ : ℕ → ScalarField Ω}

theorem path_error_limit (h : ∀ k, ProjectedWhite (Bₙ k) W (Qₙ k))
    (hq : ∀ x, Tendsto (fun k => Qₙ k x) atTop (𝓝 x)) (hf : FieldL2 P F T f)
    (hp : ∀ k, PredictableField F (gₙ k)) (hg : ∀ k, Projects P T (Qₙ k) f (gₙ k)) :
    ∀ᵐ ω ∂P, Tendsto (fun k => pathEnergy (gₙ k - f) T ω) atTop (𝓝 0) := by
  filter_upwards [ae_all_iff.mpr hg,path_fin hf] with ω hw hω
  have hi := ae_all_iff.mpr hw
  have hb (k : ℕ) : spatialEnergy (gₙ k - f) ω ≤ᵐ[volume.restrict (Ioc (0:ℝ) T)]
      spatialEnergy f ω := by
    filter_upwards [hw k] with s hs
    obtain ⟨hf',hg',he⟩ := hs
    rw [row_eq (f:=gₙ k - f) (s:=s) (ω:=ω) (hg'.sub hf'),row_eq (f:=f) (s:=s) (ω:=ω) hf']
    change ‖(hg'.sub hf').toLp _‖ₑ ^ 2 ≤ _
    rw [MemLp.toLp_sub hg' hf',he]
    exact residual_norm (h k) _
  have hl : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) T),
      Tendsto (fun k => spatialEnergy (gₙ k - f) ω s) atTop (𝓝 0) := by
    filter_upwards [hi] with s hs
    obtain ⟨hf',_,_⟩ := hs 0
    have hlim := ENNReal.Tendsto.pow (n:=2) (((hq (hf'.toLp _)).sub
      (tendsto_const_nhds (x:=hf'.toLp _))).eNorm)
    rw [sub_self,eNorm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hlim
    exact hlim.congr' (Eventually.of_forall fun k => by
      obtain ⟨hu,hv,he⟩ := hs k
      change _ = spatialEnergy (gₙ k - f) ω s
      rw [row_eq (f:=gₙ k - f) (s:=s) (ω:=ω) (hv.sub hu)]
      change _ = ‖(hv.sub hu).toLp _‖ₑ ^ 2
      rw [MemLp.toLp_sub hv hu,he])
  have hl' := tendsto_lintegral_of_dominated_convergence
    (F:=fun k => spatialEnergy (gₙ k - f) ω) (f:=fun _ => (0:ℝ≥0∞))
    (spatialEnergy f ω) (fun k => ((slice_meas (show Tail.Pred F (gₙ k-f) from
      sub_pred (hp k) hf.pred) ω).pow_const (2:ℕ)).eNorm.lintegral_prod_right')
    hb hω hl
  simpa only [pathEnergy,lintegral_zero] using hl'

def scalarErr (W : WhiteNoise P F) (B : Integral P F T) (f : ScalarField Ω) :=
  ∫⁻ ω, ‖B.scalar f T ω - WalshLine.scalar W T f T ω‖ₑ ^ 2 ∂P

theorem scalar_limit (h : ∀ k, ProjectedWhite (Bₙ k) W (Qₙ k))
    (hq : ∀ x, Tendsto (fun k => Qₙ k x) atTop (𝓝 x)) (hf : FieldL2 P F T f)
    (hfin : (∫⁻ ω, pathEnergy f T ω ∂P) ≠ ∞) :
    (∀ k, scalarErr W (Bₙ k) f ≤ 2 * ∫⁻ ω, pathEnergy f T ω ∂P) ∧
    Tendsto (fun k => scalarErr W (Bₙ k) f) atTop (𝓝 0) := by
  choose g pg hg p l he using fun k => projected_input (h k) hf
  have hb k := scalar_error_le (h k) hf (pg k) (hg k) (p k) (l k) (he k)
  have hd k := input_error_le (h k) (hg k)
  refine ⟨fun k => (hb k).trans (mul_le_mul_of_nonneg_left (lintegral_mono_ae (hd k)) zero_le),?_⟩
  have hm k : Measurable (pathEnergy (g k - f) T) :=
    ((sub_pred (pg k) hf.pred).measurable_pathEnergy T).mono (F.le T) le_rfl
  have hl := tendsto_lintegral_of_dominated_convergence
    (F:=fun k => pathEnergy (g k-f) T) (f:=fun _ => (0:ℝ≥0∞))
    (pathEnergy f T) hm hd hfin (path_error_limit h hq hf pg hg)
  have h₂ := ENNReal.Tendsto.const_mul (a:=2) hl (Or.inr (by norm_num))
  rw [lintegral_zero,mul_zero] at h₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂
    (fun _ => zero_le) hb

def inputEnergy (P : Measure Ω) (T : ℝ≥0) (G : Input Ω) :=
  ∫⁻ ω, ∫⁻ p, ‖slice G ω p‖ₑ ^ 2 ∂Clock.spaceTime T ∂P

theorem coord_energy (hg : InputL2 P F T G) :
    inputEnergy P T G =
      ∑' i, ∫⁻ ω, pathEnergy (coord (Conv.basis i) G) T ω ∂P := by
  have hm (i : Conv.indices) : Measurable (pathEnergy (coord (Conv.basis i) G) T) :=
    ((hg.coord_mem _).pred.measurable_pathEnergy T).mono (F.le T) le_rfl
  rw [← lintegral_tsum (fun i => (hm i).aemeasurable)]
  apply lintegral_congr
  intro ω
  have he (i : Conv.indices) := path_eq (hg.coord_mem (Conv.basis i)) ω
  simp_rw [he]
  have hx (i : Conv.indices) : Measurable (fun p =>
      ‖slice (coord (Conv.basis i) G) ω p‖ₑ ^ 2) :=
    (slice_meas (show Tail.Pred F (coord (Conv.basis i) G) from
      (hg.coord_mem _).pred) ω).eNorm.pow_const _
  rw [← lintegral_tsum (fun i => (hx i).aemeasurable)]
  exact lintegral_congr fun p => Theory10.parseval_en Conv.basis (slice G ω p)

def vectorErr (W : WhiteNoise P F) (B : Integral P F T) (G : Input Ω) :=
  ∫⁻ ω, ‖B.vector G T ω - WalshLine.vector W T G T ω‖ₑ ^ 2 ∂P

theorem vector_split (h : ProjectedWhite B W Q) (hg : InputL2 P F T G) :
    vectorErr W B G = ∑' i, scalarErr W B (coord (Conv.basis i) G) := by
  let f := fun i : Conv.indices => coord (Conv.basis i) G
  have hm (i : Conv.indices) : Measurable (fun ω =>
      ‖B.scalar (f i) T ω - WalshLine.scalar W T (f i) T ω‖ₑ ^ 2) := by
    have h₁ : Measurable (B.scalar (f i) T) :=
      (h.adapt _ (hg.coord_mem _) T le_rfl).mono (F.le T) le_rfl
    have h₂ : Measurable (WalshLine.scalar W T (f i) T) :=
      ((WalshLine.spec W T).adapt _ (hg.coord_mem _) T le_rfl).mono (F.le T) le_rfl
    exact (h₁.sub h₂).eNorm.pow_const _
  unfold scalarErr
  rw [← lintegral_tsum (fun i => (hm i).aemeasurable)]
  have he (i : Conv.indices) : ∀ᵐ ω ∂P,
      ⟪Conv.basis i,B.vector G T ω - WalshLine.vector W T G T ω⟫ =
        B.scalar (f i) T ω - WalshLine.scalar W T (f i) T ω := by
    filter_upwards [B.test _ hg (Conv.basis i), WalshLine.test W hg (Conv.basis i)]
      with ω h₁ h₂
    rw [inner_sub_right,h₁,h₂]
  apply lintegral_congr_ae
  filter_upwards [ae_all_iff.mpr he] with ω hw
  rw [Theory10.parseval_en Conv.basis]
  exact tsum_congr fun i => by rw [hw i]

private lemma count_limit {ι : Type*} [Countable ι] {R : ι → ℝ≥0∞} {Y : ℕ → ι → ℝ≥0∞}
    (hr : (∑' i, R i) ≠ ∞) (hb : ∀ k i, Y k i ≤ R i)
    (hl : ∀ i, Tendsto (fun k => Y k i) atTop (𝓝 0)) :
    Tendsto (fun k => ∑' i, Y k i) atTop (𝓝 0) := by
  letI : MeasurableSpace ι := ⊤
  letI : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  have hf : (∫⁻ i, R i ∂Measure.count) ≠ ∞ := by rwa [lintegral_count]
  have hh := tendsto_lintegral_of_dominated_convergence
    (μ:=Measure.count) (F:=Y) (f:=fun _ => (0:ℝ≥0∞))
    R (fun k => measurable_of_countable _) (fun k => ae_of_all _ (hb k)) hf (ae_of_all _ hl)
  simpa only [lintegral_zero,lintegral_count] using hh

/-- Full output-space convergence, even for different output bases.
    The projection acts on input space and the white driver is fixed. -/
theorem same_W_vector_limit (h : ∀ k, ProjectedWhite (Bₙ k) W (Qₙ k))
    (hq : ∀ x, Tendsto (fun k => Qₙ k x) atTop (𝓝 x))
    (hg : InputL2 P F T G) (hfin : inputEnergy P T G ≠ ∞) :
    Tendsto (fun k => vectorErr W (Bₙ k) G) atTop (𝓝 0) := by
  let R (i : Conv.indices) := ∫⁻ ω, pathEnergy (coord (Conv.basis i) G) T ω ∂P
  have hr : (∑' i, R i) ≠ ∞ := by
    rw [coord_energy hg] at hfin
    exact hfin
  have hri i : R i ≠ ∞ := ne_top_of_le_ne_top hr (le_tsum R i)
  have hs i := scalar_limit h hq (hg.coord_mem (Conv.basis i)) (hri i)
  have h2 : (∑' i, 2 * R i) ≠ ∞ := by
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (by norm_num) hr
  simp_rw [fun k => vector_split (h k) hg]
  exact count_limit h2 (fun k i => (hs i).1 k) (fun i => (hs i).2)

end OrderChain.Gaussian
#check OrderChain.Gaussian.scalar_limit
#check OrderChain.Gaussian.same_W_vector_limit
#print axioms OrderChain.Gaussian.scalar_error_le
#print axioms OrderChain.Gaussian.path_error_limit
#print axioms OrderChain.Gaussian.scalar_limit
#print axioms OrderChain.Gaussian.same_W_vector_limit
