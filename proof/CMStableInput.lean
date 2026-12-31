import CMMarkedTransfer

/-! The stable input is constructed for all B106 parameters and every
positive physical scale. The branch selector L is read from the mark
and count array by the terminal time. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Group17.StableArray
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical
variable {α : Index}
open Unified Unified.Local16 G23.JointLaw
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
  Strong.cad_standard
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (N : MarkedPRM α P F) [F.IsComplete P] [F.IsRightContinuous] {h : ℝ≥0}
open SHEClosed.Actual.Tight
open DotCM.Mix (raw4 raw4_meas raw4_ok profile profile_closed fourth cond_sum)

open Unified.Local17 SHEUnified.Group11
open SHEUnified.Group11.Source (Z)
open DotCM.Mix (restore restore_mass restored_raw restore_focus sourceDiagnostics
  read_source outputBound originalZoom originalZoom_time)

open Unified.Local17.Zoom.Jump (markUnit)
variable {γ : ℝ} {b : Strong.Fixed α.val} {ρ : Measure MarkedData} [IsProbabilityMeasure ρ]
    {K : Strong.Laws MarkedData} [IsMarkovKernel K] {r : Strong.Reader MarkedData}
    {w : MarkedData → ℝ} {s : ℝ≥0} {x c : ℝ}

omit [IsProbabilityMeasure ρ] in
theorem state_known (ha : RootAux.Admissible α.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r)
    (μ : Strong.State) (t : ℝ≥0) :
    Measurable[markPast N t] (atState r μ t) := by
  have hm : Measurable (atState r μ t) :=
    (measurable_pi_apply t).comp
      (measurable_subtypeVal.comp (hr.measurable.comp (measurable_const.prodMk measurable_id)))
  have X := Strong.realize_marked N μ (b:=b) ha hr
  have hA := Strong.marked_adapted (b:=b) X t
  exact fun _ hs => ⟨hm hs,hA hs⟩

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem markPast_mono : Monotone (markPast N) := by
  intro t u h S hs
  exact ⟨hs.1,Couple.jumpPast_mono N h _ hs.2⟩

omit [F.IsRightContinuous] in
theorem mark_known (t : ℝ≥0) :
    @Measurable Ω MarkedData (F t) (markPast N t) (fullArray N .all) :=
  fun _ hs => ((Couple.jumpPast_le N t).trans inf_le_left) _ hs.2

structure Prepared (ρ : Measure MarkedData) (r : Strong.Reader MarkedData) (μ : Strong.State)
    (w : MarkedData → ℝ) (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (L : Set MarkedData) (T : MarkedData → MarkedData) : Prop where
  original : MeasurePreserving (fullArray N .all) P ρ
  low_known : MeasurableSet[markPast N (s+h)] L
  low_exact : ∀ᵐ ω ∂P, fullArray N .all ω ∈ L ↔ N.N ω ∈ beforeLow α s hh x hc
  inverse : Function.Involutive T
  law : MeasurePreserving T ρ ρ
  causal : ∀ t, @Measurable _ _ (markPast N t) (markPast N t) T
  weight : ∀ᵐ z ∂ρ, w (T z) = w z
  config : ∃ g : Measure Point → MarkedData, Measurable g ∧
    fullArray N .all =ᵐ[P] g ∘ N.N ∧
    ∀ᵐ ν ∂P.map N.N, T (g ν) = g (physicalEdit α s hh x hc ν)
  after : ∀ᵐ ω ∂P, ∀ v,
    atState r μ (s+h+v) (fullArray N .all ω) =
      (r (atState r μ (s+h) (fullArray N .all ω),futureArray N (s+h) ω)).val v ∧
    atState r μ (s+h+v) (T (fullArray N .all ω)) =
      (r (atState r μ (s+h) (T (fullArray N .all ω)),futureArray N (s+h) ω)).val v

theorem stable_input (ha : RootAux.Admissible α.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r)
    (μ : Strong.State) (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (mw : Measurable[markPast N s] w) :
    ∃ L T, Prepared N ρ r μ w s hh x hc L T := by
  have X := Strong.realize_marked N μ (b:=b) ha hr
  have mp := (Strong.marked_original_map (b:=b) X hr).1
  obtain ⟨g,T,f,mg,hg,hi,mt,ht,mf,hf,he⟩ := same_marked_future N ha hr μ s hh x hc
  obtain ⟨L,ml,hl⟩ := low_array N s hh x hc
  have hw := weight_unchanged N s hh x hc mg hg mt.measurable ht mw
  rw [mp.map_eq] at hw
  refine ⟨L,T,mp,ml,hl,hi,mt,edit_known N s hh x hc mg hg mt.measurable ht,
    hw,⟨g,mg,hg,ht⟩,?_⟩
  rw [← mp.map_eq] at he
  filter_upwards [hf,ae_of_ae_map mp.measurable.aemeasurable he] with ω h1 h2 v
  rw [h1]
  exact ⟨congrArg (fun p => p.val v) h2.2.1,congrArg (fun p => p.val v) h2.2.2⟩

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure ρ] in
theorem success_edit (μ : Strong.State) {hh : 0 < h} {hc : 1 < c} {L : Set MarkedData}
    {T : MarkedData → MarkedData} (p : Prepared N ρ r μ w s hh x hc L T) :
    ∃ g : Measure Point → MarkedData, Measurable g ∧ fullArray N .all =ᵐ[P] g ∘ N.N ∧
    ∀ᵐ ω ∂P, fullArray N .all ω ∈ L →
      ∃ q : Point, first (actualBand α s hh x hc) q (N.N ω) ∧
        rank α c (q.2.2 / markUnit α h) < 1/2 ∧
        let z := unrank α c (rank α c (q.2.2 / markUnit α h) + 1/2)
        q.2.2 / markUnit α h < z ∧ z ∈ Icc 1 c ∧
        let J := rest (actualBand α s hh x hc) (N.N ω)
        N.N ω = J + Measure.dirac q ∧
        T (fullArray N .all ω) = g (J + Measure.dirac (q.1,q.2.1,markUnit α h * z)) := by
  obtain ⟨g,mg,hg,ht⟩ := p.config
  have mn : Measurable N.N := Measure.measurable_of_measurable_coe _ N.eval
  refine ⟨g,mg,hg,?_⟩
  filter_upwards [hg,p.low_exact,ae_of_ae_map mn.aemeasurable ht] with ω e h1 h2 hl
  obtain ⟨q,hq,hr⟩ := h1.mp hl
  obtain ⟨h3,h4,h5,h6⟩ := physical_low s hh x hc hq hr
  exact ⟨q,hq,hr,h3,h4,h5,(congrArg T e).trans (h2.trans (congrArg g h6))⟩

end DotCM.Gate
#check @DotCM.Gate.state_known
#print axioms DotCM.Gate.state_known
#check @DotCM.Gate.markPast_mono
#print axioms DotCM.Gate.markPast_mono
#check @DotCM.Gate.mark_known
#print axioms DotCM.Gate.mark_known
#check @DotCM.Gate.stable_input
#print axioms DotCM.Gate.stable_input
#check @DotCM.Gate.success_edit
#print axioms DotCM.Gate.success_edit
