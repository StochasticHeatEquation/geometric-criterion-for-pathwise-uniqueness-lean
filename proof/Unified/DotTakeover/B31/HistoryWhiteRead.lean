import Unified.DotTakeover.B31.HistoryTrack
import Unified.CoupleWhiteLaw

/-! Borel recovery of the countable white-noise code from compensated
grid observations. The same decoder is valid under any white-noise law
by transport of a measurable graph for the joint noise array. -/
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported
noncomputable section
namespace SHEUnified.Group11.Fibre
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace

open SHEClosed.Actual.Tight MeasurableSpace TopologicalSpace
namespace Decode


abbrev WhiteData := Couple.WhiteIndex → ℝ

variable {Ω Δ : Type*} [m : MeasurableSpace Ω] [m' : MeasurableSpace Δ]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {Q : Measure Δ} [IsProbabilityMeasure Q] {G : Filtration ℝ≥0 m'}
    (W : WhiteNoise P F) (V : WhiteNoise Q G)

def splitWhite (y : NoiseSet → ℝ) : ArrayR × WhiteData :=
    (coordinates (fun i c (_ : Unit) =>
      Real.sqrt 2 * y ((cell i c).rectangle (start i c) (stop i c))) (),
      fun i => y (Couple.whiteRect i))

theorem splitWhite_eq :
      splitWhite ∘ (fun ω A => W.value (id A) ω) =
        fun ω => (Limit.white W ω,Couple.whiteCode W ω) := by
    funext ω
    apply Prod.ext
    · funext q
      simp only [Function.comp,splitWhite,Limit.white,coordinates,id_eq]
    rfl

theorem grid_code_law :
    P.map (fun ω => (Limit.white W ω,Couple.whiteCode W ω)) =
      Q.map (fun z => (Limit.white V z,Couple.whiteCode V z)) := by
  have hπ : Measurable splitWhite := by
    unfold splitWhite
    apply Measurable.prodMk
    · apply measurable_pi_iff.mpr
      intro q
      unfold coordinates
      cases Encodable.decode (α:=ℕ × Node) q with
      | none => exact measurable_const
      | some z =>
        obtain ⟨i,c⟩ := z
        by_cases h : 2 ≤ c.1
        · simp only [ite_eq_left h]
          exact measurable_const.mul (measurable_pi_apply _)
        simp only [ite_eq_right h]
        exact measurable_const
    exact measurable_pi_iff.mpr fun i => measurable_pi_apply _
  have h := congrArg (Measure.map splitWhite) (Couple.white_array_law W V id)
  rw [Measure.map_map hπ (measurable_pi_iff.mpr fun _ => W.measurable _),
    Measure.map_map hπ (measurable_pi_iff.mpr fun _ => V.measurable _),
    splitWhite_eq W,splitWhite_eq V] at h
  exact h

theorem code_transport {d : ArrayR → WhiteData} (hd : Measurable d)
    (he : d ∘ Limit.white W =ᵐ[P] Couple.whiteCode W) :
    d ∘ Limit.white V =ᵐ[Q] Couple.whiteCode V := by
  have hs : MeasurableSet {p : ArrayR × WhiteData | d p.1 = p.2} :=
    measurableSet_eq_fun (hd.comp measurable_fst) measurable_snd
  have h := (ae_map_iff (μ:=P) ((white_meas W).prodMk
    (Couple.measurable_whiteCode W)).aemeasurable hs).mpr he
  rw [grid_code_law W V] at h
  exact (ae_map_iff ((white_meas V).prodMk
    (Couple.measurable_whiteCode V)).aemeasurable hs).mp h

theorem generated_read {R : Ω → ArrayR} (hr : Measurable R) (hl : GridLaw P R)
    (A : NoiseSet) :
    ∃ g : ArrayR → ℝ, Measurable g ∧ g ∘ R =ᵐ[P] ⇑(generatedWhite hr hl A) := by
  let H := MeasurableSpace.comap R inferInstance
  letI : MeasurableSpace Ω := m
  have hR : Measurable[H] R := Measurable.of_comap_le le_rfl
  have hd : ∀ p ∈ withinTime A, Measurable[H] (fun ω => draw (R ω) p) := by
    rintro ⟨⟨i,c⟩,hc⟩ _
    exact measurable_const.mul ((measurable_pi_apply (address i c)).comp hR)
  let z := (ind A,generatedWhite hr hl A)
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp
    (show z ∈ closure (cellSpan hr hl (withinTime A) : Set (PlaneL × RandomL P)) from
      white_span hr hl A)
  choose f hf he using fun n => span_observed hr hl hd (hx n)
  obtain ⟨u,_,hu⟩ := (tendstoInMeasure_of_tendsto_Lp ht.snd_nhds).exists_seq_tendsto_ae
  have hm := Measurable.limsup (fun n => hf (u n))
  obtain ⟨g,hg,hg'⟩ := hm.exists_eq_measurable_comp
  refine ⟨g,hg,?_⟩
  rw [← hg']
  filter_upwards [hu,ae_all_iff.mpr he] with ω hw he'
  simp only [← he']
  exact hw.limsup_eq

theorem white_read [F.IsComplete P] {v : Paths.Field Ω}
    (hv : Paths.PredictableField F.predictable v) (hl : LocalField P v) :
    ∃ d : ArrayR → WhiteData, Measurable d ∧
      d ∘ Limit.white W =ᵐ[P] Couple.whiteCode W := by
  letI : P.IsComplete := Filtration.IsComplete.isComplete_measure F
  have hz : Measurable (whitePair W v) := white_pair_meas W hv hl
  have hp : ∀ t, now (whitePair W v) t ≤ F t :=
    past hv (limit_rep hv hl) (white_past W)
  have hi : Factors P (whitePair W v) :=
    fun t => indep_of_indep_of_le (white_after W v t) (hp t) le_rfl
  have h := realize hz hi
  have hg : GridLaw P (Prod.snd ∘ whitePair W v) := grid_white W
  let U := realize_white hz hg h
  have he : Limit.white U =ᵐ[P] Limit.white W :=
    (white_array hz hg h).symm.trans (ae_of_all _ fun ω => canonical_fixed (g := fun i c w => Real.sqrt 2 * W.value ((cell i c).rectangle (start i c) (stop i c)) w) ω)
  choose g hm ha using fun i => generated_read hz.snd hg (Couple.whiteRect i)
  let d := fun a i => g i a
  have hd : Measurable d := measurable_pi_iff.mpr hm
  refine ⟨d,hd,code_transport U W hd ?_⟩
  filter_upwards [he,ae_all_iff.mpr ha] with ω hw hv'
  funext i
  rw [Function.comp_apply,hw]
  exact hv' i

end Decode
end SHEUnified.Group11.Fibre
