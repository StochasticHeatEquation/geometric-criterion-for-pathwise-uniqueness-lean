import Unified.Theory09.Cost
import Unified.DotTakeover.ShapeStableMean
import Unified.BridgeScale
import Unified.Theory09.VectorLimit

open MeasureTheory Filter Set Unified.Stable ProbabilityTheory SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.DotTakeover.ShapeStableRemove
open Unified.Theory09 Unified.Stable.Laplace Unified.DotTakeover.ShapeStableMean Unified.DotTakeover.ShapeStableBand

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]
  {a : Index} {D : MarkedPRM a P F}
  {θ : Ω → ℝ≥0} {T : ℝ≥0} {μ : FiniteMeasure ℝ}
  {X : Paths.Process Ω} {u : Paths.Field Ω} {γ : ℝ}
  {ι : Type*} [Fintype ι] {b : ι → ℝ → ℝ}
  {φ : (ι → ℝ) → ℝ} {M : ℝ}

theorem markSpent_bound (hu : Paths.PredictableField F.predictable u)
    {f : ℝ → ℝ} (hf : Gaussian.IsTest f) (B : ℝ) (hB : ∀ y, ‖f y‖ ≤ B)
    (hγ : 0 ≤ γ) (ω : Ω) (t : ℝ≥0) :
    spent a (fun z => markField γ u f z.1 z.2) ω t ≤
      (BridgeScale.C a * (ENNReal.ofReal B) ^ a.val) *
      pathEnergy (rootRate u (a.val*γ)) t ω := by
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have ha : 0 ≤ a.val := (zero_lt_one.trans a.property.1).le
  have hsplit : before t =ᵐ[intensity a] Ioc 0 t ×ˢ univ := by
    filter_upwards [no_fixed_time a 0] with p hp
    have hp' : 0 < p.1 := lt_of_le_of_ne bot_le hp.symm
    simp [before,hp']
  have ht : {p : Point | p.1 ≤ t} = before t := rfl
  unfold spent
  rw [ht,Measure.restrict_congr_set hsplit,intensity,← Measure.restrict_prod_eq_prod_univ]
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have hpre : NNReal.toReal ⁻¹' Ioc (0:ℝ) (t:ℝ) = Ioc 0 t := by ext; simp
  have hm : Measure.map NNReal.toReal
      (((volume : Measure ℝ).comap NNReal.toReal).restrict (Ioc 0 t)) =
      volume.restrict (Ioc (0:ℝ) (t:ℝ)) := by
    rw [← hpre,← Measure.restrict_map he.measurable measurableSet_Ioc,
      he.map_comap,NNReal.range_coe,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (show Ioc (0:ℝ) (t:ℝ) ⊆ Ici 0 from fun _ hx => hx.1.le)]
  have hmeas : Measurable (fun p : Point => Stable.cost (markField γ u f ω p)) := cost_cont.measurable.comp (markField_measurable hu γ hf.1.continuous.measurable ω)
  change (∫⁻ p : Point, Stable.cost (markField γ u f ω p) ∂(((volume : Measure ℝ).comap NNReal.toReal).restrict (Ioc 0 t)).prod (volume.prod (marks a))) ≤ _
  rw [lintegral_prod _ hmeas.aemeasurable, pathEnergy_power hu (mul_nonneg ha hγ),
    Clock.spaceTime,lintegral_prod _ (Clock.measurable_power hu _ ω).aemeasurable]
  rw [← hm, he.lintegral_map]
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_lt_top (BridgeScale.C_lt_top a)
    (ENNReal.rpow_lt_top_of_nonneg ha ENNReal.ofReal_lt_top.ne)).ne]
  apply lintegral_mono
  intro r
  change (∫⁻ p : ℝ × ℝ, Stable.cost (markField γ u f ω (r,p)) ∂volume.prod (marks a)) ≤ _
  have hsec : Measurable (fun p : ℝ × ℝ => Stable.cost (markField γ u f ω (r,p))) := hmeas.comp (measurable_prodMk_left (x := r))
  rw [lintegral_prod _ hsec.aemeasurable]
  change _ ≤ (BridgeScale.C a * (ENNReal.ofReal B)^a.val) * ∫⁻ y : ℝ, Clock.power u (a.val*γ) ω ((r:ℝ),y)
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_lt_top (BridgeScale.C_lt_top a)
    (ENNReal.rpow_lt_top_of_nonneg ha ENNReal.ofReal_lt_top.ne)).ne]
  apply lintegral_mono
  intro y
  simp only [markField,Clock.power,Real.toNNReal_coe]
  rw [BridgeScale.cost_scale]
  have hn : 0 ≤ (u r ω y : ℝ)^γ := Real.rpow_nonneg (NNReal.coe_nonneg _) _
  have hb : ‖f y * (u r ω y : ℝ)^γ‖ₑ ^ a.val ≤
      (ENNReal.ofReal B)^a.val * ENNReal.ofReal ((u r ω y : ℝ)^(a.val*γ)) := by
    rw [Real.eNorm_eq_ofReal_abs,abs_mul,abs_of_nonneg hn,ENNReal.ofReal_mul (abs_nonneg _),
      ENNReal.mul_rpow_of_nonneg _ _ ha,
      ENNReal.ofReal_rpow_of_nonneg hn ha,← Real.rpow_mul (NNReal.coe_nonneg _),mul_comm γ a.val]
    exact mul_le_mul_left (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hB y)) ha) _
  rw [mul_assoc]
  gcongr
  simpa only [← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg (u r ω y)) (mul_nonneg ha hγ), ENNReal.ofReal_coe_nnreal] using hb

#print axioms markSpent_bound

theorem shapeStop_jumpSize_paid (S : LocalSolution D γ μ X u)
    (hb : ∀ i, Gaussian.IsTest (b i)) (A : ℝ) (cap : ℕ) (T t : ℝ≥0) :
    let σ := shapeStop X u A (a.val*γ) cap T t
    let θ := endTime σ T
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ ω, spent a (jumpSize γ u b) ω (θ ω) ≤ C := by
  classical
  intro σ θ
  have hγ := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).le.trans S.admissible.1
  have ha : 0 ≤ a.val := (zero_lt_one.trans a.property.1).le
  choose B hB using fun i => (hb i).2.exists_bound_of_continuous (hb i).1.continuous
  let C := fun i => (BridgeScale.C a * (ENNReal.ofReal (B i))^a.val) * (cap:ℝ≥0∞)
  have hC (i) : C i < ∞ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (BridgeScale.C_lt_top a)
      (ENNReal.rpow_lt_top_of_nonneg ha ENNReal.ofReal_lt_top.ne)) (ENNReal.natCast_lt_top cap)
  refine ⟨∑ i, C i, ENNReal.sum_lt_top.mpr fun i _ => hC i,?_⟩
  intro ω
  have hs : σ ω ≤ (Clock.massStop (fun t => X t ω) T cap : WithTop ℝ≥0) :=
    (min_le_right ..).trans (min_le_left ..)
  have ht (ω) : σ ω ≤ T :=
    ((min_le_right ..).trans (min_le_left ..)).trans (WithTop.coe_le_coe.mpr (Clock.massStop_le ..))
  have hθeq : (θ ω : WithTop ℝ≥0) = σ ω := endTime_eq ht ω
  have hrate : (θ ω : WithTop ℝ≥0) ≤ energyStop (rootRate u (a.val*γ)) cap ω := by
    rw [hθeq]
    exact (min_le_right ..).trans ((min_le_right ..).trans
      ((min_le_right ..).trans (min_le_left ..)))
  have henergy := pathEnergy_le ω hrate
  let v := fun i (z : Ω × Point) => markField γ u (b i) z.1 z.2
  have hmono : spent a (jumpSize γ u b) ω (θ ω) ≤ ∑ i, spent a (v i) ω (θ ω) := by
    unfold spent
    rw [← lintegral_finsetSum (f := fun i p => Stable.cost (v i (ω,p))) _ (fun i _ =>
      cost_cont.measurable.comp (markField_measurable S.paths.predictable γ (hb i).1.continuous.measurable ω))]
    exact lintegral_mono fun p => vector_cost_sum (markVector γ u b (ω,p))
  refine hmono.trans (Finset.sum_le_sum fun i _ => ?_)
  exact (markSpent_bound S.paths.predictable (hb i) (B i) (hB i) hγ ω (θ ω)).trans
    (mul_le_mul_right henergy _)

#print axioms shapeStop_jumpSize_paid

theorem movingGap_paid_atStop (S : LocalSolution D γ μ X u)
    (hb : ∀ i, Gaussian.IsTest (b i))
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0))) (ht : ∀ ω, θ ω ≤ T)
    (h : BoundedDerivatives φ M) {C : ℝ≥0∞} (hC : C < ∞)
    (hPaid : ∀ ω, spent a (jumpSize γ u b) ω (θ ω) ≤ C) (n : ℕ) :
    let A := movingGap D μ X θ γ u b φ n
    compensatedBill D θ A ∧ ∀ ω,
      ‖markBill (fun _ => intensity a) θ A ω‖ ≤
        (ENNReal.ofReal (2*M + 2*M) * C).toReal := by
  intro A
  let B := ENNReal.ofReal (2*M+2*M)
  have hB : B < ∞ := ENNReal.ofReal_lt_top
  have hm (ω : Ω) (p : Point) (hp : p.1 ≤ θ ω) :
      ‖A ω p‖ₑ ≤ B * Stable.cost (jumpSize γ u b (ω,p)) :=
    movingGap_bound S hb h θ n ω p hp
  constructor
  · obtain ⟨v,hv,he⟩ := markError_pred S hb h
    obtain ⟨w,hw,he'⟩ := bandError_pred S hb hθ h n
    have hvw : MarkedPredictable F (fun z => |w z - v z|) :=
      continuous_abs.measurable.comp (Measurable.sub hw hv)
    refine bill_of_majorant D hθ ht hvw ?_ hB hm
      (lt_of_le_of_lt (lintegral_mono (g := fun _ => C) hPaid) (by simpa using hC))
    filter_upwards [he,he'] with ω hv' hw' p hp
    rw [show A ω p = |bandError D μ X θ γ u b φ n ω p -
      markError X γ u b φ ω p| from rfl,hv' p hp,hw' p hp]
  · intro ω
    have hl : ‖markBill (fun _ => intensity a) θ A ω‖ₑ ≤ B * C := by
      apply (eNorm_integral_le_lintegral_eNorm _).trans
      refine le_trans ?_ (mul_le_mul_right (hPaid ω) B)
      rw [spent,← lintegral_const_mul' _ _ hB.ne]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (before_meas _)] with p hp
      exact hm ω p hp
    simpa only [toReal_eNorm] using ENNReal.toReal_mono (ENNReal.mul_lt_top hB hC).ne hl

theorem bandError_bill_atStop (S : LocalSolution D γ μ X u)
    (hb : ∀ i, Gaussian.IsTest (b i))
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0))) (ht : ∀ ω, θ ω ≤ T)
    (h : BoundedDerivatives φ M) {C : ℝ≥0∞} (hC : C < ∞)
    (hPaid : ∀ ω, spent a (jumpSize γ u b) ω (θ ω) ≤ C) (n : ℕ) :
    compensatedBill D θ (bandError D μ X θ γ u b φ n) := by
  obtain ⟨w,hw,he⟩ := bandError_pred S hb hθ h n
  refine bill_of_majorant D hθ ht hw he
    (C := ENNReal.ofReal (2*M)) ENNReal.ofReal_lt_top (γ := γ) (u := u) (b := b) ?_ ?_
  · intro ω p hp
    exact vectorError_eBound h _ _ (band_jump_control S hb θ ω p hp n)
  · exact lt_of_le_of_lt (lintegral_mono (g := fun _ => C) hPaid) (by simpa using hC)

theorem bandError_zero_after (n : ℕ) (ω : Ω) (p : Point) (hp : θ ω < p.1) :
    bandError D μ X θ γ u b φ n ω p = 0 := by
  have hg : markBand a θ γ u b n (ω,p) = 0 := by
    funext i
    exact closedBand_cut (T := θ ω) (fun _ => le_rfl) a
      (fun z => markField γ u (b i) z.1 z.2) n ω p hp
  simp [bandError,vectorError,hg]

theorem bandError_bill_eq (n : ℕ) (ω : Ω) (N : Measure Point) (ht : θ ω ≤ T) :
    (∫ p in before T, bandError D μ X θ γ u b φ n ω p ∂N) =
      ∫ p in before (θ ω), bandError D μ X θ γ u b φ n ω p ∂N := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := before T)
      (fun p hp => bandError_zero_after n ω p (ht.trans_lt (lt_of_not_ge hp))),
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := before (θ ω))
      (fun p hp => bandError_zero_after n ω p (lt_of_not_ge hp))]

theorem vector_remove_mean_paid (S : LocalSolution D γ μ X u)
    (hb : ∀ i, Gaussian.IsTest (b i))
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0))) (ht : ∀ ω, θ ω ≤ T)
    {C : ℝ≥0∞} (hC : C < ∞) (hPaid : ∀ ω, spent a (jumpSize γ u b) ω (θ ω) ≤ C) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∀ (φ : (ι → ℝ) → ℝ) (M : ℝ), BoundedDerivatives φ M →
      let K := markBill (fun _ => intensity a) θ (markError X γ u b φ)
      let Kn := fun n => markBill (fun _ => intensity a) θ (bandError D μ X θ γ u b φ (j n))
      Integrable K P ∧ (∀ n, Integrable (Kn n) P) ∧
      Tendsto (fun n => ∫ ω, |Kn n ω - K ω| ∂P) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ ω, Kn n ω ∂P) atTop (𝓝 (∫ ω, K ω ∂P)) := by
  obtain ⟨j,hj,hp⟩ := vector_remove_actual S hθ ht hb
  refine ⟨j,hj,?_⟩
  intro φ M h K Kn
  have hSpend : (∫⁻ ω, spent a (jumpSize γ u b) ω (θ ω) ∂P) < ∞ :=
    lt_of_le_of_lt (lintegral_mono (g := fun _ => C) hPaid) (by simpa using hC)
  have hK : Integrable K P := (markError_compensated S hb hθ ht h hSpend).2.1
  have hKn (n) : Integrable (Kn n) P := (bandError_bill_atStop S hb hθ ht h hC hPaid (j n)).2.1
  let G := fun n => markBill (fun _ => intensity a) θ (movingGap D μ X θ γ u b φ (j n))
  have hg (n) := movingGap_paid_atStop S hb hθ ht h hC hPaid (j n)
  have hG : Tendsto (fun n => ∫ ω, G n ω ∂P) atTop (𝓝 0) := by
    have h₀ : (0:ℝ) = ∫ _ : Ω, (0:ℝ) ∂P := by simp
    rw [h₀]
    refine tendsto_integral_of_dominated_convergence
      (fun _ => (ENNReal.ofReal (2*M + 2*M) * C).toReal)
      (fun n => (hg n).1.2.1.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (hg n).2) ?_
    filter_upwards [hp] with ω hw
    exact (hw (θ ω) le_rfl φ M h).2.2.2
  refine ⟨hK,hKn,?_,?_⟩
  · refine squeeze_zero (fun n => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_) hG
    refine integral_mono_ae ((hKn n).sub hK).abs (hg n).1.2.1 ?_
    filter_upwards [hp] with ω hw
    obtain ⟨h₁,h₂,_⟩ := (hw (θ ω) le_rfl φ M h).2
    change |(∫ p in before (θ ω), bandError D μ X θ γ u b φ (j n) ω p ∂intensity a) -
      (∫ p in before (θ ω), markError X γ u b φ ω p ∂intensity a)| ≤ _
    rw [← integral_sub (h₂ n) h₁]
    exact abs_integral_le_integral_abs
  · have hdom (n) : dist (∫ ω, Kn n ω ∂P) (∫ ω, K ω ∂P) ≤ ∫ ω, G n ω ∂P := by
      rw [Real.dist_eq,← integral_sub (hKn n) hK]
      refine abs_integral_le_integral_abs.trans ?_
      refine integral_mono_ae ((hKn n).sub hK).abs (hg n).1.2.1 ?_
      filter_upwards [hp] with ω hw
      obtain ⟨h₁,h₂,_⟩ := (hw (θ ω) le_rfl φ M h).2
      change |(∫ p in before (θ ω), bandError D μ X θ γ u b φ (j n) ω p ∂intensity a) -
        (∫ p in before (θ ω), markError X γ u b φ ω p ∂intensity a)| ≤ _
      rw [← integral_sub (h₂ n) h₁]
      exact abs_integral_le_integral_abs
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) hdom hG

#print axioms movingGap_paid_atStop
#print axioms bandError_bill_atStop
#print axioms bandError_zero_after
#print axioms bandError_bill_eq
#print axioms vector_remove_mean_paid

theorem value_abs_bound (D : MarkedPRM a P F) {g : Ω × Point → ℝ}
    (hg : MarkedPredictable F g) (hi : Integrable g (P.prod (intensity a))) (t : ℝ≥0) :
    (∫ ω, |D.value g t ω| ∂P) ≤ 2 * ∫ z, |g z| ∂P.prod (intensity a) := by
  let A := fun ω p => |g (ω,p)|
  let J := markBill D.N (fun _ => t) A
  let K := markBill (fun _ => intensity a) (fun _ => t) A
  have hp : MarkedPredictable F (fun z => |g z|) := continuous_abs.measurable.comp hg
  have hI : (∫⁻ ω, ∫⁻ p in before t, ‖|(g (ω,p))|‖ₑ ∂intensity a ∂P) < ∞ := by
    refine lt_of_le_of_lt (b := ∫⁻ ω, ∫⁻ p, ‖|(g (ω,p))|‖ₑ ∂intensity a ∂P) (lintegral_mono fun ω => ?_) ?_
    · exact lintegral_mono' Measure.restrict_le_self le_rfl
    · rw [← lintegral_prod _ hp.measurable.eNorm.aemeasurable]
      exact hi.abs.hasFiniteIntegral
  obtain ⟨hJ,hK,hEq⟩ := bill_compensation D hp (isStoppingTime_const F t) (fun _ => le_rfl)
    (ae_of_all _ fun _ _ _ => rfl) hI
  change Integrable J P at hJ
  change Integrable K P at hK
  change (∫ ω, J ω ∂P) = ∫ ω, K ω ∂P at hEq
  have hval := (value_centered D hg hi t).1
  have hb : (∫ ω, |D.value g t ω| ∂P) ≤ ∫ ω, J ω + K ω ∂P := by
    refine integral_mono_ae hval.abs (hJ.add hK) ?_
    apply ae_of_all
    intro ω
    unfold MarkedPRM.value raw J K markBill A
    exact (abs_sub _ _).trans (add_le_add abs_integral_le_integral_abs abs_integral_le_integral_abs)
  have hfull := hi.abs.integral_prod_left
  have hKbound : (∫ ω, K ω ∂P) ≤ ∫ z, |g z| ∂P.prod (intensity a) := by
    rw [integral_prod _ hi.abs]
    refine integral_mono_ae hK hfull ?_
    filter_upwards [hi.prod_right_ae] with ω hω
    exact setIntegral_le_integral hω.abs (ae_of_all _ fun p => abs_nonneg _)
  exact hb.trans (by rw [integral_add hJ hK,hEq,two_mul]; exact add_le_add hKbound hKbound)

theorem memLp_abs_le_eps {f : Ω → ℝ} (hf : MemLp f 2 P) {ε : ℝ} (hε : 0 < ε) :
    (∫ ω, |f ω| ∂P) ≤ ε + (∫ ω, f ω^2 ∂P)/ε := by
  have hI := hf.integrable one_le_two
  have hS := hf.integrable_sq
  have hh := hS.const_mul ε⁻¹
  have hj := (integrable_const ε).add hh
  refine (integral_mono_ae hI.abs hj (ae_of_all _ fun ω => ?_)).trans_eq ?_
  · change |f ω| ≤ ε + ε⁻¹ * f ω ^ 2
    have hp : |f ω| * ε ≤ ε^2 + f ω^2 := by
      nlinarith [sq_nonneg (|f ω|-ε),sq_abs (f ω)]
    rw [show ε + ε⁻¹ * f ω ^ 2 = (ε^2 + f ω^2)/ε by field_simp <;> ring]
    exact (le_div_iff₀ hε).mpr hp
  · rw [integral_add' (integrable_const ε) hh,integral_const,probReal_univ,one_smul]
    change ε + (∫ ω, ε⁻¹ * f ω^2 ∂P) = _
    rw [integral_const_mul]
    ring

#print axioms value_abs_bound
#print axioms memLp_abs_le_eps

theorem compensated_abs_bound (D : MarkedPRM a P F) {g : Ω × Point → ℝ}
    {I : ℝ≥0 → Ω → ℝ} (hi : Compensated D g I)
    (hc : (∫⁻ z, Stable.cost (g z) ∂P.prod (intensity a)) < ∞)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ≥0) :
    Integrable (I t) P ∧
      (∫ ω, |I t ω| ∂P) ≤ ε +
        ((∫⁻ z, Stable.cost (g z) ∂P.prod (intensity a)).toReal)/ε +
        2*((∫⁻ z, Stable.cost (g z) ∂P.prod (intensity a)).toReal) := by
  let E := {z : Ω × Point | ‖g z‖ₑ ^ 2 ≤ ‖g z‖ₑ}
  let f := E.indicator g
  let v := Eᶜ.indicator g
  let Q := P.prod (intensity a)
  let k := ∫⁻ z, Stable.cost (g z) ∂Q
  have h := hi.predictable
  have he : MeasurableSet[F.predictable.prod inferInstance]
      {p : (ℝ≥0 × Ω) × ℝ × ℝ | (p.1.2,p.1.1,p.2) ∈ E} := by
    unfold MarkedPredictable at h
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact measurableSet_le (h.eNorm.pow_const 2) h.eNorm
  have hf : MarkedPredictable F f := Measurable.indicator h he
  have hv : MarkedPredictable F v := Measurable.indicator h he.compl
  have hfd (z : Ω × Point) : ENNReal.ofReal ((f z)^2) ≤ Stable.cost (g z) := by
    by_cases hz : z ∈ E
    · rw [show f z = g z from indicator_of_mem hz _,Stable.cost,min_eq_left hz]
      rw [Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs]
    · simp [f,hz]
  have hvd (z : Ω × Point) : ‖v z‖ₑ ≤ Stable.cost (g z) := by
    by_cases hz : z ∈ E
    · simp [v,hz]
    · rw [show v z = g z from indicator_of_mem (mem_compl hz) _,Stable.cost,min_eq_right (le_of_not_ge hz)]
  have hf2 : MemLp f 2 Q := by
    rw [memLp_two_iff_integrable_sq hf.measurable.aestronglyMeasurable]
    refine ⟨(hf.measurable.pow_const 2).aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr
      (lt_of_le_of_lt (lintegral_mono (fun z => ?_)) hc)⟩
    rw [Real.eNorm_eq_ofReal_abs,abs_of_nonneg (sq_nonneg _)]
    exact hfd z
  have hv1 : Integrable v Q :=
    ⟨hv.measurable.aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr
      (lt_of_le_of_lt (lintegral_mono hvd) hc)⟩
  have hsum : (fun ω p => f (ω,p) + v (ω,p)) = fun ω p => g (ω,p) := by
    funext ω p
    by_cases hz : (ω,p) ∈ E <;> simp [f,v,hz]
  let L : Localization a P F f :=
    ⟨fun n _ => (n : ℝ≥0),fun n => isStoppingTime_const F (n:ℝ≥0),
      fun n => stopped_memLp (isStoppingTime_const F (n:ℝ≥0)) hf2,
      fun r => .of_forall fun _ => by
        obtain ⟨n,hn⟩ := exists_nat_ge r
        exact ⟨n, WithTop.coe_le_coe.mpr hn⟩⟩
  have hl := localOne_of_integrable hv1
  have h₁ := D.integral_spec L.cost_finite hf
  have h₂ := (D.canonical_iff v _).mp (D.converges_one hv hl)
  have heq := hi.isIntegral.unique (hsum ▸ Stable.IsIntegral.add (g := f) (f := v) h₁ h₂ L.cost_finite hl.localCost hf hv)
  have ht := (h₁.localized_eq hf L t).trans (D.localized_of_square hf L hf2 t)
  have hx : I t =ᵐ[P] D.process hf hf2 t + D.value v t := by
    filter_upwards [heq,ht] with ω hw hk
    exact (hw t).trans (congrArg (fun x => x + D.value v t ω) hk)
  have hJ := (D.process_martingale hf hf2).integrable t
  have hV := (value_centered D hv hv1 t).1
  have hJ2 : MemLp (D.process hf hf2 t) 2 P :=
    MemLp.ae_eq (D.process_ae hf hf2 t).symm (Lp.memLp _)
  have hJbound : (∫ ω, D.process hf hf2 t ω^2 ∂P) ≤ k.toReal := by
    rw [D.process_isometry]
    have hI : Integrable (fun z => f z^2) (Q.restrict (untilSet (fun _ : Ω => (t : WithTop ℝ≥0)))) := hf2.integrable_sq.restrict
    have hn : 0 ≤ᵐ[Q.restrict (untilSet (fun _ : Ω => (t : WithTop ℝ≥0)))] (fun z => f z^2) :=
      ae_of_all _ fun _ => sq_nonneg _
    have hb : ENNReal.ofReal (∫ z in untilSet (fun _ : Ω => (t : WithTop ℝ≥0)), f z^2 ∂Q) ≤ k := by
      rw [ofReal_integral_eq_lintegral_ofReal hI hn]
      exact (lintegral_mono hfd).trans (lintegral_mono' Measure.restrict_le_self le_rfl)
    simpa only [ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)] using ENNReal.toReal_mono hc.ne hb
  have hVbound : (∫ z, |v z| ∂Q) ≤ k.toReal := by
    have hb : ENNReal.ofReal (∫ z, |v z| ∂Q) ≤ k := by
      rw [ofReal_integral_eq_lintegral_ofReal hv1.abs (ae_of_all _ fun _ => abs_nonneg _)]
      exact lintegral_mono fun z => by simpa only [Real.eNorm_eq_ofReal_abs] using hvd z
    simpa only [ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _)] using ENNReal.toReal_mono hc.ne hb
  have hI := (hJ.add hV).congr hx.symm
  refine ⟨hI,?_⟩
  rw [integral_congr_ae (hx.mono fun ω hw => congrArg abs hw)]
  have hbound : (∫ ω, |(D.process hf hf2 t + D.value v t) ω| ∂P) ≤
      (∫ ω, |D.process hf hf2 t ω| ∂P) + ∫ ω, |D.value v t ω| ∂P := by
    rw [← integral_add' hJ.abs hV.abs]
    exact integral_mono_ae (hJ.add hV).abs (hJ.abs.add hV.abs) (ae_of_all _ fun ω => abs_add_le _ _)
  exact hbound.trans (add_le_add ((memLp_abs_le_eps hJ2 hε).trans (add_le_add_right
    (div_le_div_of_nonneg_right hJbound hε.le) _)) ((value_abs_bound D hv hv1 t).trans
      (mul_le_mul_of_nonneg_left hVbound (by norm_num))))

#print axioms compensated_abs_bound

theorem compensated_l1_convergence (D : MarkedPRM a P F)
    {g : Ω × Point → ℝ} {v : ℕ → Ω × Point → ℝ}
    {J : ℝ≥0 → Ω → ℝ} {K : ℕ → ℝ≥0 → Ω → ℝ}
    (hj : Compensated D g J) (hk : ∀ n, Compensated D (v n) (K n))
    (hCost : (∫⁻ z, Stable.cost (g z) ∂P.prod (intensity a)) < ∞)
    (hDom : ∀ n z, |v n z| ≤ |g z|) (hLim : ∀ z, Tendsto (fun n => v n z) atTop (𝓝 (g z)))
    (t : ℝ≥0) :
    (∀ n, Integrable (fun ω => K n t ω - J t ω) P) ∧
    Tendsto (fun n => ∫ ω, |K n t ω - J t ω| ∂P) atTop (𝓝 0) := by
  let Q := P.prod (intensity a)
  let C := fun n => ∫⁻ z, Stable.cost ((v n - g) z) ∂Q
  have hCd (n) (z) : Stable.cost ((v n-g) z) ≤ 4 * Stable.cost (g z) := cost_diff (hDom n z) le_rfl
  have hMajor : (∫⁻ z, 4 * Stable.cost (g z) ∂Q) < ∞ := by
    rw [lintegral_const_mul' _ _ (by norm_num : (4:ℝ≥0∞) ≠ ∞)]
    exact ENNReal.mul_lt_top (by norm_num) hCost
  have hCfin (n) : C n < ∞ := lt_of_le_of_lt (lintegral_mono (hCd n)) hMajor
  have hClim : Tendsto C atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := Q)]
    refine tendsto_lintegral_of_dominated_convergence _ (fun n => cost_cont.measurable.comp ((hk n).sub hj).predictable.measurable)
      (fun n => ae_of_all _ (hCd n)) hMajor.ne ?_
    apply ae_of_all
    intro z
    have hh := (hLim z).sub (tendsto_const_nhds (x := g z))
    simpa only [Pi.sub_apply,sub_self,cost_zero,Function.comp_def] using (cost_cont.tendsto 0).comp (by simpa using hh)
  have hR : Tendsto (fun n => (C n).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hClim
  refine ⟨fun n => (compensated_abs_bound D ((hk n).sub hj) (hCfin n) (by norm_num : (0:ℝ)<1) t).1,?_⟩
  rw [tendsto_order]
  constructor
  · intro x hx
    exact Eventually.of_forall (fun n => hx.trans_le (integral_nonneg fun _ => abs_nonneg _))
  · intro x hx
    have hε := half_pos hx
    have hB : Tendsto (fun n => x/2 + (C n).toReal/(x/2) + 2*(C n).toReal) atTop (𝓝 (x/2)) := by
      have hh := (tendsto_const_nhds (x := x/2)).add (hR.div_const (x/2)) |>.add
        ((tendsto_const_nhds (x := (2:ℝ))).mul hR)
      simpa using hh
    filter_upwards [hB.eventually (gt_mem_nhds (half_lt_self hx))] with n hn
    exact ((compensated_abs_bound D ((hk n).sub hj) (hCfin n) hε t).2).trans_lt hn

theorem stopped_band_terminal_l1 (S : LocalSolution D γ μ X u) (hf : Gaussian.IsTest f)
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0))) (ht : ∀ ω, θ ω ≤ T)
    (hPaid : (∫⁻ ω, spent a (fun z => markField γ u f z.1 z.2) ω (θ ω) ∂P) < ∞) :
    (∀ n, Integrable (fun ω => bandProjection D μ X θ γ u f n T ω -
      Gaussian.pair (X (θ ω) ω) f) P) ∧
    Tendsto (fun n => ∫ ω, |bandProjection D μ X θ γ u f n T ω -
      Gaussian.pair (X (θ ω) ω) f| ∂P) atTop (𝓝 0) := by
  obtain ⟨_,I,hI,he⟩ := S.equation _ hf
  let g₀ := fun z : Ω × Point => markField γ u f z.1 z.2
  let g := g₀ - (later θ).indicator g₀
  let J := I - (fun s ω => I s ω - I (min (θ ω) s) ω)
  have hj : Compensated D g J := hI.sub (hI.after_stop hθ)
  let v := fun n => bandTest a θ γ u f n
  let K := fun n => D.value (v n)
  have hs (n) := bandTest_simple S hθ hf n
  have hInt (n) : Integrable (v n) (P.prod (intensity a)) := by
    obtain ⟨W,hW⟩ := (hs n).support
    obtain ⟨B,hB⟩ := (hs n).bounded
    exact MarkedPRM.finite_integrable W (hs n).pred hB hW P
  have hk (n) : Compensated D (v n) (K n) := by
    have hloc := localOne_of_integrable (hInt n)
    exact ((D.canonical_iff _ _).mp (D.converges_one (hs n).pred hloc)).compensated (hs n).pred hloc.localCost
  have hcost : (∫⁻ z, Stable.cost (g z) ∂P.prod (intensity a)) < ∞ := by
    have hm : Measurable (fun z : Ω × Point => Stable.cost (g z)) := cost_cont.measurable.comp hj.predictable.measurable
    rw [lintegral_prod _ hm.aemeasurable]
    refine lt_of_eq_of_lt (lintegral_congr fun ω => ?_) hPaid
    rw [spent,← lintegral_indicator (measurableSet_le measurable_fst measurable_const)]
    apply lintegral_congr
    intro p
    by_cases hp : θ ω < p.1
    · simp [g,later,hp,hp.not_ge]
    · simp [g,g₀,later,hp,le_of_not_gt hp]
  have hdom (n) (z) : |v n z| ≤ |g z| := (canonical hj.predictable a).dom n z
  have hlim (z) : Tendsto (fun n => v n z) atTop (𝓝 (g z)) := (canonical hj.predictable a).lim z
  obtain ⟨hI,hL⟩ := compensated_l1_convergence D hj hk hcost hdom hlim T
  have heq (n : ℕ) : (fun ω => K n T ω - J T ω) =ᵐ[P] fun ω =>
      bandProjection D μ X θ γ u f n T ω - Gaussian.pair (X (θ ω) ω) f := by
    filter_upwards [he] with ω hw
    have hmin : min (θ ω) T = θ ω := min_eq_left (ht ω)
    have h := (hw (θ ω)).2.2.2
    unfold K J bandProjection projectionBase
    simp only [Pi.sub_apply,hmin,v,h]
    ring
  refine ⟨fun n => (hI n).congr (heq n),hL.congr' (.of_forall fun n => ?_)⟩
  exact integral_congr_ae ((heq n).mono fun ω hw => congrArg abs hw)

#print axioms compensated_l1_convergence
#print axioms stopped_band_terminal_l1

theorem joint_band_ucp_after (S : LocalSolution D γ μ X u)
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0))) (ht : ∀ ω, θ ω ≤ T)
    (hb : ∀ i, Gaussian.IsTest (b i)) (j : ℕ → ℕ) (hj : StrictMono j) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ p : Point,
      0 < p.1 → p.1 ≤ θ ω →
      ‖pastBand D μ X θ γ u b (j (k n)) ω p - pastVector X b ω p‖ ≤ (1/2:ℝ)^n := by
  let E := fun (l n : ℕ) (i : ι) => {ω | ∃ t ≤ T,
    (1/2:ℝ)^l < |bandProjection D μ X θ γ u (b i) (j n) t ω -
      Gaussian.pair (X (min (θ ω) t) ω) (b i)|}
  have hE (l : ℕ) : Tendsto (fun n => P (⋃ i, E l n i)) atTop (𝓝 0) := by
    have hi (i : ι) : Tendsto (fun n => P (E l n i)) atTop (𝓝 0) :=
      (projection_ucp S hθ (hb i) T _ (by positivity)).comp hj.tendsto_atTop
    have hs : Tendsto (fun n => ∑ i, P (E l n i)) atTop (𝓝 (∑ _ : ι, (0:ℝ≥0∞))) :=
      tendsto_finsetSum _ fun i _ => hi i
    simp only [Finset.sum_const_zero] at hs
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun _ => zero_le) (fun n => measure_iUnion_fintype_le P (E l n))
  obtain ⟨k,hk,hu⟩ := outer_diagonal (B := fun l n => ⋃ i, E l n i) hE
  refine ⟨k,hk,?_⟩
  filter_upwards [hu,S.paths.cadlag,ae_all_iff.mpr fun i =>
    ae_all_iff.mpr fun n => bandRead_left S hθ (hb i) n] with ω hw hx hm
  filter_upwards [hw] with n hn p hp hle
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have : (𝓝[<] p.1).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hp⟩
  have hl := ((pair_cont (hb i)).tendsto _).comp (hx.tendsto_nhdsLT_leftLim p.1)
  rw [Real.norm_eq_abs]
  apply le_of_tendsto (((hm i (j (k n)) p.1).sub hl).abs)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' := (show s < p.1 from hs).le.trans hle
  apply le_of_not_gt
  intro h
  apply hn
  exact mem_iUnion.mpr ⟨i,s,hs'.trans (ht ω),by rw [min_eq_right hs']; exact h⟩

#print axioms joint_band_ucp_after

theorem stopped_band_nonlinear_terminal_l1 (S : LocalSolution D γ μ X u)
    (hb : ∀ i, Gaussian.IsTest (b i))
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0))) (ht : ∀ ω, θ ω ≤ T)
    (h : BoundedDerivatives φ M)
    (hPaid : ∀ i, (∫⁻ ω, spent a (fun z => markField γ u (b i) z.1 z.2) ω (θ ω) ∂P) < ∞)
    (hBand : ∀ n, Integrable (fun ω => φ (fun i => bandProjection D μ X θ γ u (b i) n T ω)) P) :
    let Y := fun ω => φ (fun i => Gaussian.pair (X (θ ω) ω) (b i))
    let Yn := fun n ω => φ (fun i => bandProjection D μ X θ γ u (b i) n T ω)
    Integrable Y P ∧ (∀ n, Integrable (fun ω => Yn n ω-Y ω) P) ∧
    Tendsto (fun n => ∫ ω, |Yn n ω-Y ω| ∂P) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ ω, Yn n ω ∂P) atTop (𝓝 (∫ ω, Y ω ∂P)) := by
  classical
  intro Y Yn
  let V := fun ω i => Gaussian.pair (X (θ ω) ω) (b i)
  let U := fun n ω i => bandProjection D μ X θ γ u (b i) n T ω
  let d := fun n ω i => U n ω i - V ω i
  have hd (i : ι) := stopped_band_terminal_l1 S (hb i) hθ ht (hPaid i)
  have hdm (n : ℕ) : Integrable (d n) P := integrable_pi_iff.mpr fun i => (hd i).1 n
  have hUa (n : ℕ) : Measurable (U n) := Measurable.of_eval fun i =>
    ((band_adapted S hθ (hb i) n) T).mono (F.le T) le_rfl
  have hVm : AEStronglyMeasurable V P := by
    have heq : V = fun ω => U 0 ω - d 0 ω := by
      funext ω i
      simp only [d,Pi.sub_apply]
      ring
    rw [heq]
    exact (hUa 0).aestronglyMeasurable.sub (hdm 0).aestronglyMeasurable
  have hYm := h.smooth.continuous.comp_aestronglyMeasurable hVm
  have hM := (norm_nonneg _).trans (h.first 0)
  let W := fun n ω => ∑ i, |d n ω i|
  have hW (n : ℕ) : Integrable (W n) P :=
    integrable_finsetSum _ fun i _ => ((hd i).1 n).abs
  have hBound (n : ℕ) (ω : Ω) : ‖Yn n ω - Y ω‖ ≤ M*W n ω := by
    have hnorm : ‖d n ω‖ ≤ W n ω := by
      apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (d n ω i))).mpr
      intro i
      simpa only [Real.norm_eq_abs] using
        (Finset.single_le_sum (f := fun j => |d n ω j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
    have hV : V ω + d n ω = U n ω := by
      funext i
      simp only [d,Pi.add_apply]
      ring
    have hh := jump_norm_bound h (V ω) (d n ω)
    rw [hV] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hnorm hM)
  have hDiff (n : ℕ) : Integrable (fun ω => Yn n ω-Y ω) P :=
    ((hW n).const_mul M).mono' ((hBand n).aestronglyMeasurable.sub hYm) (ae_of_all _ (hBound n))
  have hYi : Integrable Y P := by
    convert (hBand 0).sub (hDiff 0) using 1
    funext ω
    simp only [Pi.sub_apply]
    ring
  have hWlim : Tendsto (fun n => ∫ ω, W n ω ∂P) atTop (𝓝 0) := by
    have hh : Tendsto (fun n => ∑ i, ∫ ω, |d n ω i| ∂P) atTop (𝓝 (∑ _ : ι, (0:ℝ))) :=
      tendsto_finsetSum _ fun i _ => (hd i).2
    simp only [Finset.sum_const_zero] at hh
    refine hh.congr' (.of_forall fun n => ?_)
    dsimp only [W]
    rw [integral_finsetSum _ fun i _ => ((hd i).1 n).abs]
  have hBlim : Tendsto (fun n => M * ∫ ω, W n ω ∂P) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hWlim (f := fun _ => M)
  have hE : Tendsto (fun n => ∫ ω, |Yn n ω-Y ω| ∂P) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_) hBlim
    rw [← integral_const_mul]
    exact integral_mono_ae (hDiff n).abs ((hW n).const_mul M) (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hBound n ω)
  refine ⟨hYi,hDiff,hE,?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hE
  rw [Real.dist_eq,← integral_sub (hBand n) hYi]
  exact abs_integral_le_integral_abs

#print axioms stopped_band_nonlinear_terminal_l1

theorem bandHeat_massCap_bound (hb : ∀ i, Gaussian.IsTest (b i))
    (cap : ℕ) (hcap : ∀ ω, θ ω ≤ Clock.massStop (fun t => X t ω) T cap) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ω, ∀ᵐ s ∂(volume.restrict (Ioc (0:ℝ) T)), ‖bandHeat X θ b ω s‖ ≤ B := by
  classical
  choose C hC using fun i => (second_test (hb i)).2.exists_bound_of_continuous (second_test (hb i)).1.continuous
  let B := ∑ i, (1/2:ℝ) * |C i| * (cap:ℝ)
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => by positivity
  refine ⟨B,hB,fun ω => ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (show ∀ᵐ s ∂(volume : Measure ℝ), s ≠ (θ ω:ℝ) from ae_iff.mpr (by simp))] with s hs hne
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro i
  by_cases hle : s ≤ (θ ω:ℝ)
  · have hlt : s.toNNReal < θ ω := by
      rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ hs.1.le]
      exact lt_of_le_of_ne hle hne
    have hmass : ((X s.toNNReal ω).mass : ℝ) ≤ cap := by
      by_contra! H
      exact (hlt.trans_le (hcap ω)).not_ge (csInf_le (OrderBot.bddBelow _) (Or.inr H))
    have hh : ‖halfDrift X (b i) ω s‖ ≤ (1/2:ℝ) * |C i| * (cap:ℝ) := by
      unfold halfDrift Gaussian.drift
      rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      have hbnd := Clock.pairing_bound (fun y => (hC i y).trans (le_abs_self _)) (X s.toNNReal ω)
      have hpair := hbnd.trans (mul_le_mul_of_nonneg_left hmass (abs_nonneg _))
      exact (mul_le_mul_of_nonneg_left hpair (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)
    rw [bandHeat,indicator_of_mem hle]
    exact hh.trans (Finset.single_le_sum (f := fun j => (1/2:ℝ) * |C j| * (cap:ℝ))
      (fun j _ => by positivity) (Finset.mem_univ i))
  · rw [bandHeat,indicator_of_notMem hle,norm_zero]
    exact hB

set_option maxHeartbeats 600000 in
theorem stopped_band_heat_mean_limit (S : LocalSolution D γ μ X u)
    (hb : ∀ i, Gaussian.IsTest (b i))
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0)))
    (cap : ℕ) (hcap : ∀ ω, θ ω ≤ Clock.massStop (fun t => X t ω) T cap)
    (h : BoundedDerivatives φ M) (j : ℕ → ℕ)
    (hU : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ p : Point,
      0 < p.1 → p.1 ≤ θ ω →
      ‖pastBand D μ X θ γ u b (j n) ω p - pastVector X b ω p‖ ≤ (1/2:ℝ)^n) :
    let H := fun ω => ∫ s in (0:ℝ)..(T:ℝ),
      fderiv ℝ φ (pastVector X b ω (s.toNNReal,0,0)) (bandHeat X θ b ω s)
    let Hn := fun n ω => ∫ s in (0:ℝ)..(T:ℝ),
      fderiv ℝ φ (fun i => bandRead D μ X θ γ u (b i) (j n) ω s.toNNReal) (bandHeat X θ b ω s)
    Integrable H P ∧ (∀ n, Integrable (Hn n) P) ∧
      Tendsto (fun n => ∫ ω, Hn n ω ∂P) atTop (𝓝 (∫ ω, H ω ∂P)) := by
  classical
  intro H Hn
  let ν := (volume : Measure ℝ).restrict (Ioc (0:ℝ) T)
  letI : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  obtain ⟨B,hB,hBnd⟩ := bandHeat_massCap_bound hb cap hcap
  have hM := (norm_nonneg _).trans (h.first 0)
  let A := M*B * ν.real univ
  have hA : 0 ≤ A := by positivity
  have hInt (n) : Integrable (Hn n) P := stable_band_heat_integrable_massCap S hb hθ cap hcap h (j n)
  choose V hV hVe using fun i => halfDrift_joint_ae S (hb i)
  have hS : ∀ᵐ ω ∂P, Tendsto (fun n => Hn n ω) atTop (𝓝 (H ω)) ∧ ∀ n, ‖Hn n ω‖ ≤ A := by
    filter_upwards [hU,ae_all_iff.mpr fun i => bandRead_meas S hθ (hb i),ae_all_iff.mpr hVe] with ω hu hm hv
    let L := fun s : ℝ => pastVector X b ω (s.toNNReal,0,0)
    let Ln := fun n (s : ℝ) i => bandRead D μ X θ γ u (b i) (j n) ω s.toNNReal
    let G := fun s : ℝ => bandHeat X θ b ω s
    let Z := fun s => fderiv ℝ φ (L s) (G s)
    let Zn := fun n s => fderiv ℝ φ (Ln n s) (G s)
    have hG : Measurable G := by
      apply Measurable.of_eval
      intro i
      change Measurable ((Iic (θ ω : ℝ)).indicator (halfDrift X (b i) ω))
      apply Measurable.indicator _ measurableSet_Iic
      have he : halfDrift X (b i) ω = fun s => V i (ω,s) := funext fun s => (hv i s).symm
      rw [he]
      exact (hV i).comp measurable_prodMk_left
    have hZm (n) : Measurable (Zn n) := by
      have hL : Measurable (Ln n) := Measurable.of_eval fun i => (hm i (j n)).comp measurable_real_toNNReal
      have hr := (h.smooth.continuous.measurable.comp (hL.add hG)).sub (h.smooth.continuous.measurable.comp hL)
      have he := vectorError_meas (vectorError_cont h) hL hG
      change Measurable (fun s : ℝ => fderiv ℝ φ (Ln n s) (G s))
      convert hr.sub he using 1
      funext s
      simp only [vectorError,Pi.sub_apply,Function.comp_apply,Pi.add_apply]
      ring
    have hNorm (n) : ∀ᵐ s ∂ν, ‖Zn n s‖ ≤ M*B := by
      filter_upwards [hBnd ω] with s hs
      exact ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (h.first _) (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left hs hM)
    have hlim : ∀ᵐ s ∂ν, Tendsto (fun n => Zn n s) atTop (𝓝 (Z s)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      by_cases hle : s ≤ (θ ω:ℝ)
      · have hs' := Real.toNNReal_pos.mpr hs.1
        have hθ' := Real.toNNReal_le_iff_le_coe.mpr hle
        have hL : Tendsto (fun n => Ln n s) atTop (𝓝 (L s)) := by
          rw [tendsto_iff_dist_tendsto_zero]
          exact squeeze_zero' (.of_forall fun _ => dist_nonneg)
            (hu.mono fun n hn => by rw [dist_eq_norm]; exact hn (s.toNNReal,0,0) hs' hθ')
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
        have hc : Continuous (fun x : ι → ℝ => fderiv ℝ φ x (G s)) :=
          (h.smooth.continuous_fderiv (by norm_num)).clm_apply continuous_const
        exact (hc.tendsto _).comp hL
      · have hG0 : G s = 0 := by
          funext i
          simp [G,bandHeat,hle]
        simp [Zn,Z,hG0]
    have hCon := tendsto_integral_of_dominated_convergence (fun _ => M*B)
      (fun n => (hZm n).aestronglyMeasurable) (integrable_const _) hNorm hlim
    constructor
    · simpa only [H,Hn,intervalIntegral.integral_of_le (NNReal.coe_nonneg T),ν,Z,Zn,L,Ln,G] using hCon
    · intro n
      change ‖∫ s in (0:ℝ)..(T:ℝ), Zn n s‖ ≤ A
      rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg T)]
      exact norm_integral_le_of_norm_le_const (hNorm n)
  have hHm := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hInt n).aestronglyMeasurable)
    (hS.mono fun _ hw => hw.1)
  have hHb : ∀ᵐ ω ∂P, ‖H ω‖ ≤ A := by
    filter_upwards [hS] with ω hw
    exact le_of_tendsto hw.1.norm (.of_forall hw.2)
  have hHi : Integrable H P := (integrable_const A).mono' hHm hHb
  exact ⟨hHi,hInt,tendsto_integral_of_dominated_convergence (fun _ => A) (fun n => (hInt n).aestronglyMeasurable)
    (integrable_const _) (fun n => hS.mono fun _ hw => hw.2 n) (hS.mono fun _ hw => hw.1)⟩

#print axioms bandHeat_massCap_bound
#print axioms stopped_band_heat_mean_limit

theorem stable_shapeStop_nonlinear_mean (S : LocalSolution D γ μ X u)
    (hb : ∀ i, Gaussian.IsTest (b i)) (A : ℝ) (hA : 0 < A)
    (cap : ℕ) (T t : ℝ≥0) (h : BoundedDerivatives φ M) :
    let σ := shapeStop X u A (a.val*γ) cap T t
    let θ := endTime σ T
    let v := φ (fun i => Gaussian.pair μ (b i))
    let Y := fun ω => φ (fun i => Gaussian.pair (X (θ ω) ω) (b i))
    let J := markBill (fun _ => intensity a) θ (markError X γ u b φ)
    let H := fun ω => ∫ s in (0:ℝ)..(T:ℝ),
      fderiv ℝ φ (pastVector X b ω (s.toNNReal,0,0)) (bandHeat X θ b ω s)
    Integrable Y P ∧ Integrable J P ∧ Integrable H P ∧
      (∫ ω, Y ω ∂P) = v + (∫ ω, H ω ∂P) + ∫ ω, J ω ∂P := by
  intro σ θ v Y J H
  have hs (ω) : σ ω ≤ (Clock.massStop (fun t => X t ω) T cap : WithTop ℝ≥0) :=
    (min_le_right ..).trans (min_le_left ..)
  have ht (ω) : σ ω ≤ T := (hs ω).trans (WithTop.coe_le_coe.mpr (Clock.massStop_le ..))
  have hθeq (ω) : (θ ω : WithTop ℝ≥0) = σ ω := endTime_eq ht ω
  have hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0)) := by
    simp_rw [hθeq]
    exact shapeStop_time S.paths hA (a.val*γ) cap T t
  have hcap (ω) : θ ω ≤ Clock.massStop (fun t => X t ω) T cap := by
    rw [← WithTop.coe_le_coe,hθeq]
    exact hs ω
  have hT (ω) : θ ω ≤ T := (hcap ω).trans (Clock.massStop_le ..)
  obtain ⟨C,hC,hPaid⟩ := shapeStop_jumpSize_paid S hb A cap T t
  change ∀ ω, spent a (jumpSize γ u b) ω (θ ω) ≤ C at hPaid
  have hpScalar (i : ι) :
      (∫⁻ ω, spent a (fun z => markField γ u (b i) z.1 z.2) ω (θ ω) ∂P) < ∞ := by
    refine lt_of_le_of_lt (b := ∫⁻ ω, C ∂P) (lintegral_mono fun ω => ?_) (by simpa using hC)
    refine le_trans ?_ (hPaid ω)
    apply lintegral_mono
    intro p
    apply Laplace.cost_mon
    unfold jumpSize
    rw [abs_of_nonneg (norm_nonneg _)]
    exact (Real.norm_eq_abs _).ge.trans (norm_le_pi_norm (markVector γ u b (ω,p)) i)
  let Yn := fun n ω => φ (fun i => bandProjection D μ X θ γ u (b i) n T ω)
  let Jn := fun n => markBill (fun _ => intensity a) θ (bandError D μ X θ γ u b φ n)
  let Hn := fun n ω => ∫ s in (0:ℝ)..(T:ℝ),
    fderiv ℝ φ (fun i => bandRead D μ X θ γ u (b i) n ω s.toNNReal) (bandHeat X θ b ω s)
  have hFinite (n : ℕ) : Integrable (Yn n) P ∧
      (∫ ω, Yn n ω ∂P) = v + (∫ ω, Hn n ω ∂P) + ∫ ω, Jn n ω ∂P := by
    obtain ⟨hi,_,he⟩ := stable_shapeStop_band_mean S hb A (a.val*γ) hA cap T t h n
    refine ⟨hi,?_⟩
    convert he using 2
    apply integral_congr_ae
    exact ae_of_all _ fun ω => (bandError_bill_eq (D:=D) (μ:=μ) (X:=X) (θ:=θ) (γ:=γ) (u:=u) (b:=b) (φ:=φ)
      n ω (intensity a) (hT ω)).symm
  obtain ⟨hY,_,_,hYlim⟩ := stopped_band_nonlinear_terminal_l1 S hb hθ hT h hpScalar (fun n => (hFinite n).1)
  obtain ⟨j,hj,hJall⟩ := vector_remove_mean_paid S hb hθ hT hC hPaid
  obtain ⟨hJ,_,_,hJlim⟩ := hJall φ M h
  obtain ⟨k,hk,hU⟩ := joint_band_ucp_after S hθ hT hb j hj
  obtain ⟨hH,_,hHlim⟩ := stopped_band_heat_mean_limit S hb hθ cap hcap h (j ∘ k) hU
  refine ⟨hY,hJ,hH,?_⟩
  have hY' : Tendsto (fun n => ∫ ω, Yn (j (k n)) ω ∂P) atTop (𝓝 (∫ ω, Y ω ∂P)) :=
    hYlim.comp (hj.comp hk).tendsto_atTop
  have hJ' : Tendsto (fun n => ∫ ω, Jn (j (k n)) ω ∂P) atTop (𝓝 (∫ ω, J ω ∂P)) :=
    hJlim.comp hk.tendsto_atTop
  have hR : Tendsto (fun n => v + (∫ ω, Hn (j (k n)) ω ∂P) + ∫ ω, Jn (j (k n)) ω ∂P) atTop
      (𝓝 (v + (∫ ω, H ω ∂P) + ∫ ω, J ω ∂P)) :=
    (tendsto_const_nhds.add hHlim).add hJ'
  exact tendsto_nhds_unique hY' (hR.congr' (.of_forall fun n => (hFinite (j (k n))).2.symm))

#print axioms stable_shapeStop_nonlinear_mean
end Unified.DotTakeover.ShapeStableRemove
