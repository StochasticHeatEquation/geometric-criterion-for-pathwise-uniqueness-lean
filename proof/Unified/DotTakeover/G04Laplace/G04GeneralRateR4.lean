import Unified.DotTakeover.G04RateR5

open MeasureTheory Set Filter Unified Unified.Stable
open Unified.Local16
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1000000
namespace G04.Dual.SourceR2
open Recovery

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {j : Index} {α ε : ℝ}
    {v : Paths.Field Ω} {σ : Ω → WithTop ℝ≥0} {T : ℝ≥0}
    {K : Domain Ω → ℝ≥0∞}

/-- Genuine predictable test depending jointly on physical time, prior dual
state, spatial point and physical mark. No separability in mark is assumed. -/
def paidGeneral (j : Index) (α ε : ℝ) (v : Paths.Field Ω) (σ : Ω → WithTop ℝ≥0)
    (T : ℝ≥0) (K : Domain Ω → ℝ≥0∞) (q : Domain Ω) : ℝ≥0∞ :=
  (Ioc 0 (endTime T σ q.1.2)).indicator (fun t =>
    (Ici ε).indicator (fun z => K ((t,q.1.2),q.2.1,z))
      (shift j α (v t q.1.2 q.2.1) q.2.2)) q.1.1

theorem paidGeneral_meas (hv : Paths.PredictableField F.predictable v)
    (hs : IsStoppingTime F σ) (hK : Measurable[F.predictable.prod inferInstance] K) :
    Measurable[F.predictable.prod inferInstance] (paidGeneral j α ε v σ T K) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hV : Measurable (fun q : (ℝ≥0 × Ω) × ℝ => v q.1.1 q.1.2 q.2) := hv
  have ht : Measurable (fun q : ℝ≥0 × Ω => q.1) :=
    SheTheorem.Picard.predictable_time (F := F)
  have hstop : MeasurableSet {q : ℝ≥0 × Ω | q.1 ∈ Ioc 0 (endTime T σ q.2)} := by
    have eq : {q : ℝ≥0 × Ω | q.1 ∈ Ioc 0 (endTime T σ q.2)} =
        {q : ℝ≥0 × Ω | 0 < q.1 ∧ (q.1 : WithTop ℝ≥0) ≤ σ q.2} ∩
        {q : ℝ≥0 × Ω | q.1 ≤ T} := by
      ext q
      exact Core.closed_interval T q.1 (σ q.2) _ (coe_end T σ q.2)
    rw [eq]
    exact (SheTheorem.predictable_stochasticInterval hs).inter (measurableSet_le ht measurable_const)
  have hval : Measurable (fun q : Domain Ω => shift j α (v q.1.1 q.1.2 q.2.1) q.2.2) :=
    ((measurable_coe_nnreal_real.comp
      (hV.comp (measurable_fst.prodMk measurable_snd.fst))).pow_const _).mul measurable_snd.snd
  have hkm := hK.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk hval))
  have hmeas := (hkm.indicator (hval (measurableSet_Ici (a:=ε)))).indicator (measurable_fst hstop)
  convert hmeas using 1
  funext q
  let A : Set (Domain Ω) := Prod.fst ⁻¹' {q : ℝ≥0 × Ω | q.1 ∈ Ioc 0 (endTime T σ q.2)}
  let B : Set (Domain Ω) := (fun q : Domain Ω => shift j α (v q.1.1 q.1.2 q.2.1) q.2.2) ⁻¹' Ici ε
  change paidGeneral j α ε v σ T K q = A.indicator (B.indicator
    (fun q => K (q.1,q.2.1,shift j α (v q.1.1 q.1.2 q.2.1) q.2.2))) q
  by_cases ht : q.1.1 ∈ Ioc 0 (endTime T σ q.1.2)
  · have ht' : q ∈ A := ht
    by_cases hz : shift j α (v q.1.1 q.1.2 q.2.1) q.2.2 ∈ Ici ε
    · have hz' : q ∈ B := hz
      simp only [paidGeneral,indicator_of_mem ht,indicator_of_mem hz,indicator_of_mem ht',indicator_of_mem hz']
    · have hz' : q ∉ B := hz
      simp only [paidGeneral,indicator_of_mem ht,indicator_of_notMem hz,indicator_of_mem ht',indicator_of_notMem hz']
  · have ht' : q ∉ A := ht
    simp only [paidGeneral,indicator_of_notMem ht,indicator_of_notMem ht']

def markReadGeneral (j : Index) (ε : ℝ) (K : Domain Ω → ℝ≥0∞) (ω : Ω) (p : ℝ × ℝ) :=
  ∫⁻ z in Ici ε, K ((p.1.toNNReal,ω),p.2,z) ∂marks j

theorem markReadGeneral_meas (hK : Measurable[F.predictable.prod inferInstance] K) (ω : Ω) :
    Measurable (markReadGeneral j ε K ω) := by
  have h := hK.mono (MeasurableSpace.prod_mono (SheTheorem.predictable_le_ambient F) le_rfl) le_rfl
  have hc : Measurable (fun p : (ℝ × ℝ) × ℝ => K ((p.1.1.toNNReal,ω),p.1.2,p.2)) :=
    h.comp (((measurable_fst.fst.real_toNNReal).prodMk measurable_const).prodMk
      (measurable_fst.snd.prodMk measurable_snd))
  exact hc.lintegral_prod_right' (ν:=(marks j).restrict (Ici ε))

theorem section_eq_general (j : Index) (ha : 0 < α) (he : 0 < ε)
    (hv : Paths.PredictableField F.predictable v) (hs : IsStoppingTime F σ)
    (hK : Measurable[F.predictable.prod inferInstance] K) (T : ℝ≥0) (ω : Ω) :
    (∫⁻ p, paidGeneral j α ε v σ T K (view (ω,p)) ∂intensity j) =
      ∫⁻ p, markReadGeneral j ε K ω p ∂occ α v σ T ω := by
  have hm : Measurable (fun p : Point => paidGeneral j α ε v σ T K (view (ω,p))) :=
    ((paidGeneral_meas hv hs hK).comp (view_meas F)).comp measurable_prodMk_left
  have hh := markReadGeneral_meas (j:=j) (ε:=ε) hK ω
  have hd : (fun p : ℝ × ℝ => ENNReal.ofReal ((v p.1.toNNReal ω p.2 : ℝ) ^ α)) =
      Clock.power v α ω := by
    funext p
    rw [Clock.power, ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) ha.le,
      ENNReal.ofReal_coe_nnreal]
  have hw := Clock.measurable_power hv α ω
  rw [occ,← Measure.prod_restrict,Measure.restrict_univ, hd,
    lintegral_withDensity_eq_lintegral_mul _ hw hh,
    lintegral_prod _ (hw.mul hh).aemeasurable, Clock.time_comap,
    ← lintegral_indicator measurableSet_Ioc,
    intensity, lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro s
  rw [lintegral_prod (fun y => paidGeneral j α ε v σ T K (view (ω,s,y))) (hm.comp measurable_prodMk_left).aemeasurable]
  by_cases ht : s ∈ Ioc 0 (endTime T σ ω)
  · rw [indicator_of_mem ht]
    apply lintegral_congr
    intro y
    have hKa := hK.mono (MeasurableSpace.prod_mono (SheTheorem.predictable_le_ambient F) le_rfl) le_rfl
    have hk : Measurable (fun z => K ((s,ω),y,z)) :=
      hKa.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    simp only [paidGeneral,view,indicator_of_mem ht,Clock.power,markReadGeneral,Pi.mul_apply,Real.toNNReal_coe]
    rw [physical_mark j ha he _ hk]
    ac_rfl
  · simp only [paidGeneral,view,indicator_of_notMem ht,lintegral_zero]

/-- Original actual marked PRM compensation with arbitrary jointly predictable
physical mark test, including crossing atom and the closed endpoint. -/
theorem weighted_general (D : MarkedPRM j P F) (ha : 0 < α) (he : 0 < ε)
    (hv : Paths.PredictableField F.predictable v) (hs : IsStoppingTime F σ)
    (hK : Measurable[F.predictable.prod inferInstance] K) (T : ℝ≥0) :
    AEMeasurable (fun ω => ∫⁻ p, paidGeneral j α ε v σ T K (view (ω,p)) ∂D.N ω) P ∧
    (∫⁻ ω, ∫⁻ p, paidGeneral j α ε v σ T K (view (ω,p)) ∂D.N ω ∂P) =
      ∫⁻ ω, ∫⁻ p, markReadGeneral j ε K ω p ∂occ α v σ T ω ∂P := by
  have hm := paidGeneral_meas (j:=j) (α:=α) (ε:=ε) (T:=T) hv hs hK
  obtain ⟨h1,h2⟩ := graph D hm
  refine ⟨h1,h2.trans ?_⟩
  rw [lintegral_prod (fun z => paidGeneral j α ε v σ T K (view z))
    (hm.comp (view_meas F)).aemeasurable]
  exact lintegral_congr (section_eq_general j ha he hv hs hK T)

end G04.Dual.SourceR2
namespace G04.Dual.Weights
open SourceR2 Recovery
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {j : Index} {α ε : ℝ}
    {v : Paths.Field Ω} {σ : Ω → WithTop ℝ≥0} {T : ℝ≥0}
    {K : Domain Ω → ℝ≥0∞} {l : Ω → List Point}

/-- Sum over exactly the accepted physical marks from the same source. -/
def generalPay (K : Domain Ω → ℝ≥0∞) (ω : Ω) (L : List Hit) : ℝ≥0∞ :=
  (L.map (fun i => K ((i.s.toNNReal,ω),i.y,i.z))).sum

theorem generalPay_eq {ω : Ω} {L : List Point} {N : Measure Point}
    (hs : ∀ᵐ p ∂N, N {p} ≠ 0)
    (hl : exactList N L (Prod.mk ω ⁻¹' admitted j α v σ T (Ici ε))) :
    (∫⁻ p, paidGeneral j α ε v σ T K (view (ω,p)) ∂N) =
      generalPay K ω (L.map (physicalHit j α v ω)) := by
  let U := Prod.mk ω ⁻¹' admitted j α v σ T (Ici ε)
  let f (p : Point) := K ((p.1,ω),p.2.1,shift j α (v p.1 ω p.2.1) p.2.2)
  have eq (p : Point) : paidGeneral j α ε v σ T K (view (ω,p)) = U.indicator f p := by
    by_cases ht : p.1 ∈ Ioc 0 (endTime T σ ω)
    · by_cases hz : shift j α (v p.1 ω p.2.1) p.2.2 ∈ Ici ε
      · have hp : p ∈ U := ⟨ht,hz⟩
        simp only [paidGeneral,view,indicator_of_mem ht,indicator_of_mem hz,indicator_of_mem hp,f]
      · have hp : p ∉ U := fun h => hz h.2
        simp only [paidGeneral,view,indicator_of_mem ht,indicator_of_notMem hz,indicator_of_notMem hp]
    · have hp : p ∉ U := fun h => ht h.1
      simp only [paidGeneral,view,indicator_of_notMem ht,indicator_of_notMem hp]
  simp_rw [eq]
  rw [sum_atoms hs hl]
  unfold generalPay
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  simp [f,physicalHit]

/-- Actual accepted physical list compensation for a joint predictable
mark test. The list is the real ordered list, not a resampled surrogate. -/
theorem actual_generalPay (D : MarkedPRM j P F) (ha : 0 < α) (he : 0 < ε)
    (hv : Paths.PredictableField F.predictable v) (hs : IsStoppingTime F σ)
    (hK : Measurable[F.predictable.prod inferInstance] K)
    (hl : listed D α ε v σ T l) :
    AEMeasurable (fun ω => generalPay K ω (hits j α v l ω)) P ∧
    (∫⁻ ω, generalPay K ω (hits j α v l ω) ∂P) =
      ∫⁻ ω, ∫⁻ p, markReadGeneral j ε K ω p ∂occ α v σ T ω ∂P := by
  obtain ⟨h1,h2⟩ := weighted_general D ha he hv hs hK T
  have eq : (fun ω => ∫⁻ p, paidGeneral j α ε v σ T K (view (ω,p)) ∂D.N ω) =ᵐ[P]
      fun ω => generalPay K ω (hits j α v l ω) := by
    filter_upwards [D.atomic_support,hl] with ω hω hlist
    exact generalPay_eq hω hlist
  exact ⟨h1.congr eq,(lintegral_congr_ae eq.symm).trans h2⟩

end G04.Dual.Weights
#print axioms G04.Dual.SourceR2.paidGeneral_meas
#print axioms G04.Dual.SourceR2.markReadGeneral_meas
#print axioms G04.Dual.SourceR2.section_eq_general
#print axioms G04.Dual.SourceR2.weighted_general
#print axioms G04.Dual.Weights.generalPay_eq
#print axioms G04.Dual.Weights.actual_generalPay
