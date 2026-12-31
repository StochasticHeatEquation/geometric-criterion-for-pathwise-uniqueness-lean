import DotBias6.QCamp
import DotBias6.RawSquarePath
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified Unified.Stable Unified.Stable.Laplace Unified.Local16 Unified.Tail Unified.BridgeScale
open scoped NNReal ENNReal RealInnerProductSpace Classical
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {a : Index}
  {P Q : Measure Ω} {R : Ω → ℝ≥0 → ℝ → ℝ} {r v T : ℝ≥0}
  {G : Set Ω} {g : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ} {l : ℝ}
  {A B : ℝ≥0∞}

variable [IsProbabilityMeasure P] {D : MarkedPRM a P F}

def cen (D : MarkedPRM a P F) (R : Ω → ℝ≥0 → ℝ → ℝ)
    (g : Ω × Point → ℝ) (t : ℝ≥0) (ω : Ω) :=
  (∫ p in before t, g (ω,p) ∂D.N ω) - ∫ p in before t, weighted R g (ω,p) ∂intensity a

theorem int_adapt (a : Index) (hg : MarkedPredictable F g) (t : ℝ≥0) :
    Measurable[F t] (fun ω => ∫ p in before t, g (ω,p) ∂intensity a) := by
  let : MeasurableSpace Ω := F t
  let c (p : Ω × Point) : Iic t := ⟨min p.2.1 t, min_le_right p.2.1 t⟩
  have hc : Measurable c := (measurable_snd.fst.min measurable_const).subtype_mk
  have hm : Measurable (fun p : Ω × Point => g (p.1,min p.2.1 t,p.2.2)) := by
    have hu := (measurable_inclusion_predictable (𝓕 := F) (i := t)).comp
      (hc.prodMk measurable_fst)
    unfold MarkedPredictable at hg
    have hv := Measurable.comp hg (hu.prodMk measurable_snd.snd)
    exact hv
  convert (hm.stronglyMeasurable.integral_prod_right'
    (ν := (intensity a).restrict (before t))).measurable using 1
  ext ω
  apply setIntegral_congr_fun (before_meas t)
  intro p hp
  simp [min_eq_left (show p.1 ≤ t from hp)]

theorem cen_adapt [F.IsComplete P] (hg : SimpleWindow a F g)
    (hw : MarkedPredictable F (weighted R g)) : Adapted F (cen D R g) := by
  intro t
  have he : cen D R g t = fun ω => D.value g t ω +
      (∫ p in before t, g (ω,p) ∂intensity a) -
        (∫ p in before t, weighted R g (ω,p) ∂intensity a) := by
    funext ω
    simp [cen,MarkedPRM.value,raw,before]
  rw [he]
  exact ((D.value_adapted hg t).add (int_adapt a hg.pred t)).sub (int_adapt a hw t)

def cenPast (D : MarkedPRM a P F) (R : Ω → ℝ≥0 → ℝ → ℝ) (g : Ω × Point → ℝ) :=
  Bias.leftWeight (cen D R g) - Bias.leftWeight (-cen D R g)

theorem cenPast_pred [F.IsComplete P] (hg : SimpleWindow a F g)
    (hw : MarkedPredictable F (weighted R g)) : MarkedPredictable F (cenPast D R g) := by
  have hc : Adapted F (cen D R g) := cen_adapt hg hw
  exact Measurable.sub (Bias.leftWeight_pred hc) (Bias.leftWeight_pred
    (show Adapted F (-cen D R g) from fun t => (hc t).neg))

theorem cenPast_eq {ω : Ω} (hf : Integrable (fun p => g (ω,p)) (D.N ω))
    (hw : Integrable (fun p => weighted R g (ω,p)) (intensity a))
    (p : Point) (hp : 0 < p.1) :
    cenPast D R g (ω,p) =
      pastRaw (D.N ω) (fun q => g (ω,q)) p.1 -
      pastRaw (intensity a) (fun q => weighted R g (ω,q)) p.1 := by
  have hc : IsCadlag (fun t => cen D R g t ω) :=
    (cadlag_cumulative hf).sub (cadlag_cumulative hw)
  have hn : IsCadlag (fun t => (-cen D R g) t ω) := by
    simpa only [Pi.neg_apply,cen,before,neg_sub,Pi.sub_def] using (cadlag_cumulative hw).sub (cadlag_cumulative hf)
  haveI : (𝓝[<] p.1).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hp⟩
  let b := pastRaw (D.N ω) (fun q => g (ω,q)) p.1 -
      pastRaw (intensity a) (fun q => weighted R g (ω,q)) p.1
  have h : Tendsto (fun t => cen D R g t ω) (𝓝[<] p.1) (𝓝 b) := by
    simpa only [univ_inter,cen,b,pastRaw,before] using
      (integral_before (hf.integrableOn (s := univ)) p.1).sub
        (integral_before (hw.integrableOn (s := univ)) p.1)
  have h' : Tendsto (fun t => (-cen D R g) t ω) (𝓝[<] p.1) (𝓝 (-b)) := h.neg
  unfold cenPast
  rw [Pi.sub_apply,Bias.leftWeight,Bias.leftWeight,upperLeft_eq hc hp,upperLeft_eq hn hp,
    tendsto_nhds_unique (hc.tendsto_nhdsLT_leftLim _) h,
    tendsto_nhds_unique (hn.tendsto_nhdsLT_leftLim _) h']
  change _ = b
  rcases le_total 0 b with hb|hb
  · rw [ENNReal.toReal_ofReal hb,ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hb)]
    simp
  · rw [ENNReal.ofReal_of_nonpos hb,ENNReal.toReal_ofReal (neg_nonneg.mpr hb)]
    simp

#print axioms cenPast_eq
#print axioms cenPast_pred
#print axioms cen_adapt
end DotBias6
