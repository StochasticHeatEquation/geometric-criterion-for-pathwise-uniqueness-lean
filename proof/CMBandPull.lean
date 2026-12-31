import CMBandPlaceLaw
import CMCutPair

/-! Transport the two conditional means from an unedited normalized
field to the full physical, unedited mark band. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Group17.StableArray
open scoped NNReal ENNReal Topology
namespace DotCM.Gate
open Classical
variable {a : Index}
open Unified Unified.Local16 G23.JointLaw
open Unified.Local17.Zoom.Jump
open DS5.Moments (markBox timeBox spaceBox)
variable {s h : ℝ≥0} {x c : ℝ}

open DotCM.Mix (CutBounds)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {v : Ω × DS5.Box.XY → ℝ} {f : Ω × Point → ℝ} {q l H : ℝ} {E : Set Ω}

def Matched (P : Measure Ω) (a : Index) (s h : ℝ≥0) (x : ℝ)
    (f : Ω × Point → ℝ) (v : Ω × DS5.Box.XY → ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ p : Point, 0 < p.1 → f (ω,put a s h x p) = DS5.Box.lifted v (ω,p)

theorem match_lift (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (mf : Measurable f) (mv : Measurable v) (j : Integrable v (P.prod DS5.Box.area))
    (e : Matched P a s h x f v) :
    let B := actualBand a s hh x hc
    IntegrableOn f (univ ×ˢ B.carrier) (P.prod (intensity a)) ∧
    bandMean B f =ᵐ[P] ((intensity a).real B.carrier) • (DS5.Box.mean v) := by
  intro B
  have hp := put_law a s hh x hc
  have hm := (MeasurePreserving.id P).prod hp
  have hL : Measurable (DS5.Box.lifted v) :=
    mv.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst))
  have h1 : ∀ᵐ p ∂DS5.Box.law a (c-1), 0 < p.1 :=
    ae_restrict_of_ae ((no_fixed_time a 0).mono fun _ h0 => bot_lt_iff_ne_bot.mpr h0)
  constructor
  · have hI := DS5.Box.lift_int a (c-1) hL j
    rw [IntegrableOn,←Measure.prod_restrict,Measure.restrict_univ]
    apply (hm.integrable_comp mf.aestronglyMeasurable).mp
    apply hI.congr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae e,
      Measure.quasiMeasurePreserving_snd.ae h1] with p he ht
    exact (he _ ht).symm
  · filter_upwards [e] with ω he
    have eω : (fun p => f (ω,put a s h x p)) =ᵐ[DS5.Box.law a (c-1)]
        fun p => DS5.Box.lifted v (ω,p) := h1.mono fun p h0 => he p h0
    have mω : Measurable (fun p : Point => f (ω,p)) := mf.comp (measurable_const (a:=ω) |>.prodMk (measurable_id (α:=Point)))
    unfold bandMean B
    rw [←hp.map_eq,integral_map hp.measurable.aemeasurable mω.aestronglyMeasurable,
      integral_congr_ae eω,DS5.Box.full_read,put_rate,Pi.smul_apply,smul_eq_mul]

theorem band_unedited {s : ℝ≥0} (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (mf : Measurable f) (mv : Measurable v) (j : CutBounds P F s E v q l H)
    (e : Matched P a s h x f v) :
    bandInput (actualBand a s hh x hc) P F s E f q l H := by
  let B := actualBand a s hh x hc
  let z := (intensity a).real B.carrier
  obtain ⟨i,u⟩ := match_lift s hh x hc mf mv j.1 e
  have ep : Matched P a s h x (powerField f q) (fun p => v p ^ q) :=
    e.mono fun _ h0 p hp => congrArg (fun t : ℝ => t^q) (h0 p hp)
  obtain ⟨i',u'⟩ := match_lift (f:=powerField f q) s hh x hc (mf.pow_const q) (mv.pow_const q) j.2.1 ep
  refine ⟨i,i',?_⟩
  filter_upwards [j.2.2,condExp_congr_ae (m:=F s) u,condExp_congr_ae (m:=F s) u',
    condExp_smul (μ:=P) z (DS5.Box.mean v) (F s),
    condExp_smul (μ:=P) z (DS5.Box.mean (fun p => v p^q)) (F s)]
      with ω hb hu hu' h1 h2 he
  rw [hu,hu',h1,h2,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  exact ⟨mul_le_mul_of_nonneg_left (hb he).1 measureReal_nonneg,
    mul_le_mul_of_nonneg_left (hb he).2 measureReal_nonneg⟩

end DotCM.Gate
#check @DotCM.Gate.match_lift
#print axioms DotCM.Gate.match_lift
#check @DotCM.Gate.band_unedited
#print axioms DotCM.Gate.band_unedited
