import Unified.Local16.AncestorShort14

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Ancestor14
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open Group17.StableArray (fullArray)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc

variable {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
  {ρ : Measure E} [IsProbabilityMeasure ρ] {sol : Family E} {K : Laws E} {f : Reader E}

/-- A source ordinary terminal path and the canonical common reader give
literally the same F_v^f, not just a comparison of marginals. -/
theorem readerF_transfer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hf : Measurable f) {J : Set ℝ} (hJ : MeasurableSet J) (ζ : ℝ)
    (t : ℝ≥0) (μ : FM) {N : Ω → E} (hN : MeasurePreserving N P ρ)
    {X : Paths.Process Ω} (hX : ∀ᵐ w ∂P, readState f μ t (N w) = X t w) :
    readerF ρ f J ζ t μ = ∫ w, payoff J ζ (X t w) ∂P := by
  unfold readerF
  have mp : Measurable (fun z : E => payoff J ζ (readState f μ t z)) := (payoff_meas hJ ζ).comp (readState_meas hf μ t)
  rw [← hN.map_eq,integral_map hN.measurable.aemeasurable mp.aestronglyMeasurable]
  exact integral_congr_ae (hX.mono fun w hw => congrArg (payoff J ζ) hw)

theorem white_readerF_actual {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {γ : ℝ} {b : Fixed 2} {W : WhiteNoise P F} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {μ : FM} (x : WhitePath W b.scheme γ μ X u)
    {ρ : Measure WhiteData} [IsProbabilityMeasure ρ] {K : Laws WhiteData} [IsMarkovKernel K]
    {f : Reader WhiteData} (hf : RepresentsFamily (WhiteLaw.{0} b.regular γ) ρ K f)
    {J : Set ℝ} (hJ : MeasurableSet J) (ζ : ℝ) (t : ℝ≥0) :
    readerF ρ f J ζ t μ = ∫ w, payoff J ζ (X t w) ∂P := by
  obtain ⟨hp,he⟩ := white_original (b:=b) x hf
  exact readerF_transfer hf.measurable hJ ζ t μ hp (he.mono fun _ hw => hw t)

theorem marked_readerF_actual {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {γ : ℝ} {δ : Stable.Index} {b : Fixed δ.val} {D : Stable.MarkedPRM δ P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FM} (x : MarkedPath D b.scheme γ μ X u)
    {ρ : Measure MarkedData} [IsProbabilityMeasure ρ] {K : Laws MarkedData} [IsMarkovKernel K]
    {f : Reader MarkedData} (hf : RepresentsFamily (MarkedLaw.{0} (α:=δ) b.regular γ) ρ K f)
    {J : Set ℝ} (hJ : MeasurableSet J) (ζ : ℝ) (t : ℝ≥0) :
    readerF ρ f J ζ t μ = ∫ w, payoff J ζ (X t w) ∂P := by
  obtain ⟨hp,he⟩ := marked_original_map (b:=b) x hf
  exact readerF_transfer hf.measurable hJ ζ t μ hp (he.mono fun _ hw => hw t)

def ReaderInitial (ρ : Measure E) (f : Reader E) : Prop :=
  ∀ μ : FM, ∀ᵐ z ∂ρ, readState f μ 0 z = μ

theorem white_reader_initial {γ : ℝ} {b : Fixed 2} (h : RootAux.Admissible 2 γ)
    {ρ : Measure WhiteData} [IsProbabilityMeasure ρ] {K : Laws WhiteData} [IsMarkovKernel K]
    {f : Reader WhiteData} (hf : RepresentsFamily (WhiteLaw.{0} b.regular γ) ρ K f) :
    ReaderInitial ρ f := by
  intro μ
  obtain ⟨S,hc,W,X,u,x⟩ := white_source b h μ
  obtain ⟨hp,he⟩ := white_original (b:=b) x hf
  rw [← hp.map_eq]
  apply (ae_map_iff hp.measurable.aemeasurable (measurableSet_eq_fun
    (readState_meas hf.measurable μ 0) measurable_const)).mpr
  filter_upwards [he,x.data.initial] with w hw h0
  exact (hw 0).trans h0

theorem marked_reader_initial {γ : ℝ} (δ : Stable.Index) {b : Fixed δ.val}
    (h : RootAux.Admissible δ.val γ) {ρ : Measure MarkedData} [IsProbabilityMeasure ρ]
    {K : Laws MarkedData} [IsMarkovKernel K] {f : Reader MarkedData}
    (hf : RepresentsFamily (MarkedLaw.{0} (α:=δ) b.regular γ) ρ K f) :
    ReaderInitial ρ f := by
  intro μ
  obtain ⟨S,hc,D,X,u,x⟩ := marked_source δ b h μ
  obtain ⟨hp,he⟩ := marked_original_map (b:=b) x hf
  rw [← hp.map_eq]
  apply (ae_map_iff hp.measurable.aemeasurable (measurableSet_eq_fun
    (readState_meas hf.measurable μ 0) measurable_const)).mpr
  filter_upwards [he,x.data.initial] with w hw h0
  exact (hw 0).trans h0

/-- Start at the paper's s_3 from deterministic ordered initial
measures on the ordinary common noise law. No independent label copies. -/
def initRow (f : Reader E) (p : FM × FM) (s : ℝ≥0) (z : E) : Row :=
  fun j => readState f (if j=0 then p.1 else p.2) s z

def initHistory (f : Reader E) (p : FM × FM) (s : ℝ≥0) (z : E) : History :=
  setRow (fun _ _ => 0) 0 (initRow f p s z)

theorem initHistory_meas (hf : Measurable f) (p : FM × FM) (s : ℝ≥0) :
    Measurable (initHistory f p s) := by
  have hm : Measurable (initRow f p s) :=
    measurable_pi_iff.mpr fun j => readState_meas hf (if j=0 then p.1 else p.2) s
  exact (setRow_meas 0).comp (measurable_const.prodMk hm)

theorem initHistory_indep (p : FM × FM) (s : ℝ≥0) (kit : ShiftKit ρ f s) :
    IndepFun (initHistory f p s) kit.g ρ :=
  (kit.tuple (fun j : ℕ => if j=0 then p.1 else p.2)).comp
    ((setRow_meas 0).comp (measurable_const.prodMk measurable_id)) measurable_id

theorem initHistory_order (hf : RepresentsFamily sol ρ K f) (p : FM × FM)
    (ho : p.1.toMeasure ≤ p.2.toMeasure) (s : ℝ≥0) :
    ∀ᵐ z ∂ρ, (initHistory f p s z 0 0).toMeasure ≤ (initHistory f p s z 0 1).toMeasure := by
  filter_upwards [hf.ordered p.1 p.2 ho] with z hz
  simpa [initHistory,setRow,initRow,readState] using hz s

theorem initHistory_gap (p : FM × FM) (s : ℝ≥0) (z : E) :
    gap (rowEdge (initHistory f p s z) 0 0) = gap (readPair f p z s) := by
  simp [rowEdge,initHistory,setRow,initRow,readPair,readState]

/-- All initial-gap observations are the exact Brownian heat of the
original deterministic positive initial increment, at s_3. -/
theorem initHistory_mean (hf : RepresentsFamily sol ρ K f) (hh : ReaderHeat ρ f)
    (p : FM × FM) (ho : p.1.toMeasure ≤ p.2.toMeasure)
    (s : ℝ≥0) (hs : 0 < s) {q : ℝ → ℝ≥0∞} (hq : Measurable q) :
    (∫⁻ z, ∫⁻ x, q x ∂(gap (rowEdge (initHistory f p s z) 0 0)).toMeasure ∂ρ) =
      ∫⁻ x, q x ∂diffuse (s:ℝ) (gap p).toMeasure := by
  simp_rw [initHistory_gap]
  have hm : Measurable (fun z => gap (readPair f p z s)) :=
    gap_meas.comp ((readPair_meas hf.measurable s).comp measurable_prodMk_left)
  rw [← mean_lintegral hm hq,reader_gap_heat hf hh p ho s hs]

/-- Exact Brownian route expectation from the original deterministic
start increment, through the actual start-time heat. -/
theorem initHistory_route_mean (hf : RepresentsFamily sol ρ K f) (hh : ReaderHeat ρ f)
    (p : FM × FM) (ho : p.1.toMeasure ≤ p.2.toMeasure)
    (s : ℝ≥0) (hs : 0 < s) (init : ShiftKit ρ f s)
    (B : ℕ → Set ℝ) (hB : ∀ n, MeasurableSet (B n))
    (d : ℕ → ℝ≥0) (hd : ∀ n, 0 < d n) (kit : ∀ n, ShiftKit ρ f (d n))
    (n j : ℕ) (hj : j < 2^n) {q : ℝ → ℝ≥0∞} (hq : Measurable q) :
    (∫⁻ z, ∫⁻ x, q x ∂(gap (rowEdge
      (historySeq B d kit (initHistory f p s) init.g n z) n j)).toMeasure ∂ρ) =
      ∫⁻ x, routeTest B d n j q x ∂diffuse (s:ℝ) (gap p).toMeasure := by
  rw [history_route_mean hf hh B hB d hd kit (initHistory_meas hf.measurable p s)
    init.preserving (initHistory_indep p s init) (initHistory_order hf p ho s) n j hj hq]
  exact initHistory_mean hf hh p ho s hs (routeTest_meas B hB d n j hq)

#print axioms readerF_transfer
#print axioms white_readerF_actual
#print axioms marked_readerF_actual
#print axioms white_reader_initial
#print axioms marked_reader_initial
#print axioms initHistory_indep
#print axioms initHistory_order
#print axioms initHistory_mean
#print axioms initHistory_route_mean
end Unified.Local16.Ancestor14
