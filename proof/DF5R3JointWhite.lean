import DF5R3JointRaw
import Unified.DotTakeover.B31.HistoryFull

/-! Joint replay. Both equations are transferred to a single white noise on
the completion of the conditional triple. The initial pair can have zero components. -/
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported
noncomputable section
namespace SHEUnified.Group11.Fibre.DF5
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace SHEClosed.Actual.Tight MeasurableSpace
set_option maxHeartbeats 1400000

variable {Ω B : Type*} [m : MeasurableSpace Ω] [mB : MeasurableSpace B]
  {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
  {L : Ω → B} {Z : Ω → Duo}

variable [F.IsComplete P] [F.IsRightContinuous] {γ : ℝ}
    {μ : FiniteMeasure ℝ} {u v : Paths.Field Ω} {X Y : Paths.Process Ω}
    {ξ η : B → FiniteMeasure ℝ} {W : WhiteNoise P F}

theorem white_replay (hL : Measurable[F 0] L) (hξ : Measurable ξ)
    (h : Shift.WhiteEvolution W γ (ξ ∘ L) X u) :
    ∀ᵐ b ∂P.map L, Replay 2 γ (ξ b) (condDistrib (whitePair W u) L P b) := by
  have hp := h.paths.predictable
  have hl := white_local h
  have ha : Admissible 2 γ := ⟨by norm_num,le_rfl,h.admissible.1,h.admissible.2⟩
  obtain ⟨hw,_⟩ := realized_white W .power ha.power ha.sub hp hl
  have hz : Measurable (whitePair W u) := white_pair_meas W hp hl
  exact conditional_replay ha (hL.mono (F.le _) le_rfl) hξ hz
    (white_trace ha hp hl hw) (white_original h hw)

theorem white_on {ν : Measure State} {z : Ω → Space}
    (ha : Admissible 2 γ) (hr : Replay 2 γ μ ν) (hz : Measurable z)
    (hp : ∀ t, seen z t ≤ F t) (he : P.map (fun ω => (z ω,Limit.white W ω)) = ν) :
    ∃ Y : Paths.Process Ω, Shift.WhiteStart W γ (fun _ => μ) Y (display z) ∧
      Identifies P (display z) Y ∧ path (display z) = z := by
  have hf : pastFilter hz ≤ F := hp
  have hv := display_pred hf
  have hl := display_local (P:=P) hf
  have hx := path_display hf
  have hm : Measurable (whitePair W (display z)) := white_pair_meas W hv hl
  have hν : P.map (whitePair W (display z)) = ν := by
    unfold whitePair
    rw [hx]
    exact he
  obtain ⟨hw,_⟩ := realized_white W .power ha.power ha.sub hv hl
  have h := replay ha hr hm hν (white_trace ha hv hl hw)
  obtain ⟨Y,hy,hd,hu,_⟩ := white ha.power ha.sub hv (limit_rep hv hl) hw h
  exact ⟨Y,white_start hy hd,hu,hx⟩

def duoLaw (Z : Ω → Duo) (L : Ω → B) (P : Measure Ω) [IsProbabilityMeasure P]
    (b : B) : ProbabilityMeasure Duo := ⟨condDistrib Z L P b,inferInstance⟩

def WhitePairOutput (γ : ℝ) (μ η : FiniteMeasure ℝ) (ν : ProbabilityMeasure Duo) : Prop :=
  ∃ (V : WhiteNoise (law₂ ν) (filt₂ ν)) (X Y : Paths.Process (Samples₂ ν)),
    Shift.WhiteStart V γ (fun _ => μ) X (leftField ν) ∧
    Shift.WhiteStart V γ (fun _ => η) Y (rightField ν) ∧
    (law₂ ν).map (whiteDuo V (leftField ν) (rightField ν)) = (ν : Measure Duo)

theorem conditional_white_pair (hL : Measurable[F 0] L)
    (hξ : Measurable ξ) (hη : Measurable η)
    (hx : Shift.WhiteEvolution W γ (ξ ∘ L) X u)
    (hy : Shift.WhiteEvolution W γ (η ∘ L) Y v) :
    ∀ᵐ b ∂P.map L, WhitePairOutput γ (ξ b) (η b) (duoLaw (whiteDuo W u v) L P b) := by
  let R := whiteDuo W u v
  have hu := hx.paths.predictable
  have hv := hy.paths.predictable
  have hR : Measurable R :=
    (white_pair_meas W hu (white_local hx)).prodMk (white_pair_meas W hv (white_local hy)).fst
  have hp (t) : now₂ R t ≤ F t := sup_le
    (past (Z:=whitePair W u) hu (limit_rep hu (white_local hx)) (white_past W) t)
    (past (Z:=whitePair W v) hv (limit_rep hv (white_local hy)) (white_past W) t)
  have hi := conditional_factors₂ hL hR hp (white_after W u)
  have hm := marginal (F:=F) hL hR meas_raw (white_all W)
  have hL' := (hL.mono (F.le _) le_rfl).aemeasurable (μ:=P)
  have h₁ := condDistrib_comp hL' hR.aemeasurable measurable_fst
  have h₂ := condDistrib_comp hL' hR.aemeasurable meas_second
  have ha : Admissible 2 γ := ⟨by norm_num,le_rfl,hx.admissible.1,hx.admissible.2⟩
  filter_upwards [hi,hm,h₁,h₂,white_replay hL hξ hx,white_replay hL hη hy]
    with b hI hM h₁' h₂' rx ry
  rw [Kernel.map_apply _ measurable_fst] at h₁'
  rw [Kernel.map_apply _ meas_second] at h₂'
  let ν := duoLaw R L P b
  obtain ⟨V,hw,hl,hr⟩ := driver₂ (ν:=ν) W hI hM
  have e₁ : (law₂ ν).map (fun z => ((record₂ ν z).1.1,Limit.white V z)) =
      condDistrib (whitePair W u) L P b := by
    calc
      _ = (law₂ ν).map (Prod.fst ∘ record₂ ν) :=
        by apply Measure.map_congr; filter_upwards [hw] with z e; exact Prod.ext rfl e
      _ = _ := by rw [← Measure.map_map measurable_fst (record_meas ν),record_map]; exact h₁'.symm
  have e₂ : (law₂ ν).map (fun z => ((record₂ ν z).2,Limit.white V z)) =
      condDistrib (whitePair W v) L P b := by
    calc
      _ = (law₂ ν).map (second ∘ record₂ ν) :=
        by apply Measure.map_congr; filter_upwards [hw] with z e; exact Prod.ext rfl e
      _ = _ := by rw [← Measure.map_map meas_second (record_meas ν),record_map]; exact h₂'.symm
  obtain ⟨X',hx',_,px⟩ := white_on (W:=V) (z:=Prod.fst ∘ Prod.fst ∘ record₂ ν)
    ha rx (record_meas ν).fst.fst hl e₁
  obtain ⟨Y',hy',_,py⟩ := white_on (W:=V) (z:=Prod.snd ∘ record₂ ν)
    ha ry (record_meas ν).snd hr e₂
  refine ⟨V,X',Y',hx',hy',(Measure.map_congr ?_).trans (record_map ν)⟩
  filter_upwards [hw] with ω he
  exact Prod.ext (Prod.ext (congrFun px ω) he) (congrFun py ω)

end SHEUnified.Group11.Fibre.DF5

#check @SHEUnified.Group11.Fibre.DF5.white_replay
#print axioms SHEUnified.Group11.Fibre.DF5.white_replay
#check @SHEUnified.Group11.Fibre.DF5.white_on
#print axioms SHEUnified.Group11.Fibre.DF5.white_on
#check @SHEUnified.Group11.Fibre.DF5.WhitePairOutput
#print axioms SHEUnified.Group11.Fibre.DF5.WhitePairOutput
#check @SHEUnified.Group11.Fibre.DF5.conditional_white_pair
#print axioms SHEUnified.Group11.Fibre.DF5.conditional_white_pair
