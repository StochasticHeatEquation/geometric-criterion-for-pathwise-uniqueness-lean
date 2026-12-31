import TriHeatBochner

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
variable {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]

open Unified.Group16Stop Unified.LinearInputs16
open Unified.Couple.Lip (slice)
variable {f g : ScalarField Ω} {S : ℝ≥0} {η : ℝ}

open scoped RealInnerProductSpace
variable {R : ℝ≥0} {W : WhiteNoise P F}

open Unified.Stable Unified.Theory10
variable {δ : Stable.Index} {D : MarkedPRM δ P F} {M : ℝ}
def kernelValue (g : ScalarField Ω) (ω : Ω) (q : ℝ≥0 × ℝ) (z : ℝ × ℝ) : ℝ :=
  heatKernel (z.1 - q.1) (z.2 - q.2) * g q.1 ω q.2

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem kernel_meas (hg : PredictableField F g) (ω : Ω) :
    Measurable (Function.uncurry (kernelValue g ω)) := by
  have hm : Measurable (vecTest g ω) :=
    (vec_meas (H:=g) hg).comp measurable_prodMk_left
  exact (LinearInputs16.heatMeas.comp
    ((measurable_snd.fst.sub (NNReal.continuous_coe.measurable.comp measurable_fst.fst)).prodMk
      (measurable_snd.snd.sub measurable_fst.snd))).mul (hm.comp measurable_fst)

omit m in
theorem kernel_drift (c : ℝ) (g : ScalarField Ω) (ω : Ω)
    (hs : ∀ t ω y, y ∉ active k → g t ω y = 0)
    (z : ℝ × ℝ) (hz : (0:ℝ) < z.1 ∧ z.1 ≤ (S:ℝ)) :
    Group16Stop.drift freeHeat (scalar Ω c) g ω z =
      c * ∫ q, kernelValue g ω q z ∂box S (active k) := by
  let w : (ℝ × ℝ) → ℝ := fun q => freeRows.kernel z q * slice g ω q
  have hw : (∫ q, kernelValue g ω q z ∂box S (active k)) =
      ∫ q, w q ∂Clock.spaceTime S := by
    let B : Set (ℝ≥0 × ℝ) := Prod.snd ⁻¹' active k
    have he : box S (active k) = (box S univ).restrict B := by
      unfold box
      rw [Measure.restrict_restrict (measurable_snd (active_meas k))]
      congr 1
      ext q
      exact ⟨fun hx => ⟨hx.2,hx.1,trivial⟩,fun hx => ⟨hx.2.1,hx.1⟩⟩
    rw [he,← Local20.Cap.box_integral S w,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun q hq => by
        simp [kernelValue,hs _ ω _ (show q.2 ∉ active k from hq)])]
    apply integral_congr_ae
    filter_upwards with q
    simp [kernelValue,w,slice,freeRows,Local20.Cap.embed]
  rw [hw]
  have hA : (∫ q, w q ∂Clock.spaceTime S) = ∫ q, w q ∂Clock.spaceTime z.1.toNNReal := by
    rw [← ClockRoot.restrict_lt (show z.1.toNNReal ≤ S by
      simpa using Real.toNNReal_mono hz.2)]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro q hq
    have hn : ¬ q.1 < z.1 := by simpa [Real.coe_toNNReal _ hz.1.le] using hq
    simp [w,freeRows,heatKernel,hn]
  rw [hA,← integral_const_mul]
  unfold Group16Stop.drift
  apply integral_congr_ae
  filter_upwards [freeRows.read z hz.1] with q hq
  change Group16Stop.backward freeHeat z q * (c * slice g ω q) =
    c * (freeRows.kernel z q * slice g ω q)
  rw [hq,mul_left_comm]

omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] in
theorem cap_drift (δ : Stable.Index) (M : ℝ) (hf : PredictableField F g)
    (hn : ∀ t ω y, 0 ≤ g t ω y)
    (hs : ∀ t ω y, y ∉ active k → g t ω y = 0)
    (hi : Theory10.Square P S (active k) (input S g)) :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂Clock.spaceTime S,
      Group16Stop.drift freeHeat (scalar Ω (correction δ M)) g ω z =
        - (vectorDrift δ S (active k) M (input S g) ω : Conv.Space) z := by
  let : IsFiniteMeasure (box S (active k)) := finite_box (active_bdd k) S
  filter_upwards [hi] with ω hw
  let Y := vecTest (input S g) ω
  have he : ∀ᵐ q ∂box S (active k), kernelValue g ω q =ᵐ[Clock.spaceTime S] ⇑(Y q) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (active_meas k))] with q hq
    have hy : Y q = g q.1 ω q.2 • Conv.atom S q.1 q.2 := by
      simp only [Y,vecTest,input,drive,freeHeat,scalar,ite_eq_left hq.1.1,one_mul]
    rw [hy,ClockRoot.strip_eq]
    apply (ae_restrict_iff' (measurableSet_Ioo.prod MeasurableSet.univ)).mpr
    filter_upwards [Restrict.atom_read S q.1 q.2 (g q.1 ω q.2)] with z hz
    intro hm
    exact (hz hm).symm
  have hx := integral_rep Y _ (hw.integrable (by norm_num)) (kernel_meas hf ω)
    (fun q z => mul_nonneg (heatKernel_nonneg _ _) (hn _ _ _)) he
  have ht := (Lp.coeFn_smul (∫ t in Ioi M, t ∂marks δ)
    (∫ q, Y q ∂box S (active k))).filter_mono (ae_mono (LinearInputs16.time_le S))
  filter_upwards [strip_time S,hx,ht] with z hz hv hm
  rw [kernel_drift _ g ω hs z hz]
  change -(∫ t in Ioi M, t ∂marks δ) * _ =
    - ((∫ t in Ioi M, t ∂marks δ) • (∫ q, Y q ∂box S (active k)) : Conv.Space) z
  rw [hm,Pi.smul_apply,smul_eq_mul,hv,neg_mul]

end SHEUnified.TriHeat
end
