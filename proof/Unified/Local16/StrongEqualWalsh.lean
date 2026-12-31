import Unified.Local16.StrongReflect

/- Almost equal sections give equal accumulated energies and hence the
same energy stops. The existing stopped Walsh uniqueness theorem then
identifies the continuous versions simultaneously at all times. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace Unified.Local16.Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
local instance EqualWalsh_nonempty : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩


open SheTheorem
open SHEUnified.Group22.PathReader (leftDensity predictable time fromPath fromPath_measurable
  reader_rn samples_limit)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEClosed.Actual (amplitude amplitude_pred)
variable {Ω Δ : Type*} [m : MeasurableSpace Ω] [l : MeasurableSpace Δ]
    {P : Measure Ω} {Q : Measure Δ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 l} {p : Δ → Ω}
    {δ : Stable.Index} {a γ : ℝ} {μ : State} {X : Ω → Cad}
    {Y : Paths.Process Δ} {u : Paths.Field Ω} {v : Paths.Field Δ}

variable {H K : ℝ≥0 → Ω → ℝ → ℝ}

def EqualField (P : Measure Ω) (H K : ℝ≥0 → Ω → ℝ → ℝ) :=
  ∀ᵐ w ∂P, ∀ᵐ t ∂time, ∀ᵐ y ∂(volume : Measure ℝ),
    H t.toNNReal w y = K t.toNNReal w y

omit [IsProbabilityMeasure P] in
theorem EqualField.energy (he : EqualField P H K) :
    ∀ᵐ w ∂P, ∀ t, pathEnergy H t w = pathEnergy K t w := by
  filter_upwards [he] with w hw t
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (t:=Ioi (0:ℝ))
    (s:=Ioc 0 (t:ℝ)) (fun _ h => h.1) hw] with s hs
  apply lintegral_congr_ae
  filter_upwards [hs] with y hy using by rw [hy]

omit [IsProbabilityMeasure P] in
theorem EqualField.stops (he : EqualField P H K) :
    ∀ᵐ w ∂P, ∀ n, energyStop H n w = energyStop K n w := by
  filter_upwards [he.energy] with w hw n
  simp only [energyStop,hw]

theorem EqualField.extend (he : EqualField P H K)
    (h : PredictableField F H) (k : PredictableField F K) :
    zeroExtendField H =ᵐ[volume.prod (P.prod volume)] zeroExtendField K := by
  let p (s : ℝ) (w : Ω) := ∀ᵐ y ∂(volume : Measure ℝ),
    zeroExtendField H (s,w,y) = zeroExtendField K (s,w,y)
  have hm : MeasurableSet {z : ℝ × Ω | p z.1 z.2} := by
    have hm : Measurable (fun z : (ℝ × Ω) × ℝ => (z.1.1,z.1.2,z.2)) :=
      (measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have hh := measurableSet_eq_fun (h.measurable_zeroExtend.comp hm) (k.measurable_zeroExtend.comp hm)
    simp only [p,ae_iff]
    exact (measurable_measure_prodMk_left (ν:=volume) hh.compl) (measurableSet_singleton 0)
  have h₁ : ∀ᵐ s ∂(volume : Measure ℝ), ∀ᵐ w ∂P, p s w := by
    apply (Measure.ae_ae_comm (p:=p) hm).mpr
    filter_upwards [he] with w hw
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hw,
      show ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 0 by simp [ae_iff]] with s hs hs0
    rcases lt_or_gt_of_ne hs0 with hn|hp
    · exact ae_of_all _ fun y => by simp [zeroExtendField,not_le_of_gt hn]
    · filter_upwards [hs hp] with y hy using by simp [zeroExtendField,hp.le,hy]
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun h.measurable_zeroExtend k.measurable_zeroExtend)).mpr
  filter_upwards [h₁] with s hs
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (h.measurable_zeroExtend.comp (measurable_prodMk_left (x:=s)))
    (k.measurable_zeroExtend.comp (measurable_prodMk_left (x:=s))))).mpr hs

variable [F.IsComplete P] [F.IsRightContinuous]

theorem walsh_same_field (W : WhiteNoise P F)
    (h : PredictableField F H) (k : PredictableField F K)
    (hl : LocallySquareIntegrable P H) (kl : LocallySquareIntegrable P K)
    (he : EqualField P H K) :
    ∀ᵐ w ∂P, ∀ t, localIntegral W h hl t w = localIntegral W k kl t w := by
  apply localIntegral_unique W h hl (localIntegral_spec W h hl).1
  refine ⟨(localIntegral_spec W k kl).1.1,fun n t => ?_⟩
  let hn := h.stopField (h.isStoppingTime_energyStop n)
  let kn := k.stopField (k.isStoppingTime_energyStop n)
  have hw : EqualField P (timeWindow 0 t (stopField (energyStop H n) H))
      (timeWindow 0 t (stopField (energyStop K n) K)) := by
    filter_upwards [he,he.stops] with w hw hstop
    filter_upwards [hw] with s hs
    filter_upwards [hs] with y hy
    simp only [timeWindow,stopField,hstop,hy]
  have eq : integralUpTo W hn (h.memLp_energyStop n) t =
      integralUpTo W kn (k.memLp_energyStop n) t := by
    unfold integralUpTo predictableIntegral
    apply congrArg (closureIntegral W)
    apply Subtype.ext
    exact MemLp.toLp_congr (timeWindow_memLp (h.memLp_energyStop n) 0 t)
      (timeWindow_memLp (k.memLp_energyStop n) 0 t) (hw.extend (hn.timeWindow 0 t) (kn.timeWindow 0 t))
  rw [eq]
  refine EventuallyEq.trans ?_ ((localIntegral_spec W k kl).1.2 n t)
  filter_upwards [he.stops] with w hw
  simp only [stoppedProcess,hw]

end Unified.Local16.Strong

#check @Unified.Local16.Strong.EqualField.energy
#print axioms Unified.Local16.Strong.EqualField.energy
#check @Unified.Local16.Strong.EqualField.stops
#print axioms Unified.Local16.Strong.EqualField.stops
#check @Unified.Local16.Strong.EqualField.extend
#print axioms Unified.Local16.Strong.EqualField.extend
#check @Unified.Local16.Strong.walsh_same_field
#print axioms Unified.Local16.Strong.walsh_same_field
