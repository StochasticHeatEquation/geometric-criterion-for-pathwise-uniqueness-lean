import Unified.DotTakeover.ClosedWindowTransferActual

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.ClosedWindow
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable Strong.cad_standard
open Strong (Fixed)
open G23.JointLaw (Joint WhiteData MarkedData WhiteLaw MarkedLaw law whiteRecord path path_meas path_agrees white_meas)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open Group17.StableArray (fullArray fullArray_meas_filtered)
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob G23.JointLaw.Space.complete G23.JointLaw.Space.rc

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
  {a γ : ℝ} {μ : State} {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem terminal_original {E : Type*} [MeasurableSpace E] {A : Ω → E}
    (h : Paths.WeakData P F a μ X u) (hA : Measurable A) (v : ℝ≥0) :
    terminal v (law P μ X A) = P.toProbabilityMeasure.map (X v) := by
  apply ProbabilityMeasure.toMeasure_injective
  change (P.map (fun w => (path μ X w,A w))).map (fun z : Joint E => z.1.val v) = P.map (X v)
  have hm : Measurable (fun z : Joint E => z.1.val v) :=
    (measurable_pi_apply v).comp (measurable_subtypeVal.comp measurable_fst)
  rw [Measure.map_map hm ((path_meas h).prodMk hA)]
  apply Measure.map_congr
  filter_upwards [path_agrees h] with w hw using hw v

theorem chance_physical {k s x : ℝ} (hs : 0 < s) {J : Set ℝ} (hJ : IsClosed J)
    {v : ℝ≥0} (ha : Adapted F X) :
    chance s k x J (P.toProbabilityMeasure.map (X v)) =
      P {w | s^(-k) * HeatStart.evolve (X v w) s x ∈ J} := by
  have hm : Measurable (fun η : State => read s k (x,η)) :=
    (read_cont hs k).measurable.comp measurable_prodMk_left
  unfold chance
  rw [ProbabilityMeasure.toMeasure_map,Measure.coe_toProbabilityMeasure]
  change (P.map (X v)) ((fun η : State => read s k (x,η)) ⁻¹' J) = _
  rw [Measure.map_apply ((ha v).mono (F.le v) le_rfl) (hJ.measurableSet.preimage hm)]
  rfl

theorem white_any_ambient {b : Fixed 2} (hγ : RootAux.Admissible 2 γ)
    {Q : State → ProbabilityMeasure (Joint WhiteData)}
    (huQ : ∀ μ R, WhiteLaw.{0} b.regular γ μ R → R = Q μ)
    {W : WhiteNoise P F} (x : WhitePath W b.scheme γ μ X u) (v : ℝ≥0) :
    terminal v (Q μ) = P.toProbabilityMeasure.map (X v) := by
  obtain ⟨S,hc,V,Y,v',y⟩ := Strong.white_source b hγ μ
  have hL : WhiteLaw.{0} b.regular γ μ (law S.P μ Y (whiteRecord V)) :=
    ⟨hγ,S,V,Y,v',⟨y.data,y.equation⟩,rfl⟩
  have he := (Strong.white_joint (b:=b) hc x y).trans (huQ μ _ hL)
  rw [← he]
  exact terminal_original x.data (white_meas W) v

theorem marked_any_ambient {δ : Stable.Index} {b : Fixed δ.val} (hγ : RootAux.Admissible δ.val γ)
    {Q : State → ProbabilityMeasure (Joint MarkedData)}
    (huQ : ∀ μ R, MarkedLaw.{0} (α:=δ) b.regular γ μ R → R = Q μ)
    {D : Stable.MarkedPRM δ P F} (x : MarkedPath D b.scheme γ μ X u) (v : ℝ≥0) :
    terminal v (Q μ) = P.toProbabilityMeasure.map (X v) := by
  obtain ⟨S,hc,J,Y,v',y⟩ := Strong.marked_source δ b hγ μ
  have hL : MarkedLaw.{0} (α:=δ) b.regular γ μ (law S.P μ Y (fullArray J .all)) :=
    ⟨hγ,S,J,Y,v',⟨y.data,y.equation⟩,rfl⟩
  have he := (Strong.marked_joint (b:=b) hc x y).trans (huQ μ _ hL)
  rw [← he]
  exact terminal_original x.data (fullArray_meas_filtered D .all) v

end Unified.DotTakeover.ClosedWindow
#print axioms Unified.DotTakeover.ClosedWindow.terminal_original
#print axioms Unified.DotTakeover.ClosedWindow.chance_physical
#print axioms Unified.DotTakeover.ClosedWindow.white_any_ambient
#print axioms Unified.DotTakeover.ClosedWindow.marked_any_ambient
