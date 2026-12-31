import DS5CutPayment
import Unified.L15Boundary.CutResult

/-! The positive event is read only at elapsed duration 2-t. This
    calculation takes the actual Brownian survival integral of the exit
    measure. The local supermartingale and the eighth loss are derived. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified
open Unified.Local16.Strong Unified.Theory07.Killing
open SHEUnified.Group19.Killed (Right)
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart DS5.Success
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Cut
set_option maxHeartbeats 1000000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {q H a K A h k b R : ℝ}
  {p : Trial P F q H a K A h} {X : Paths.Process Ω} {θ : Ω → Ω} {δ : Ω → State}
  {E : Type} [MeasurableSpace E] {ρ : Measure E} [IsProbabilityMeasure ρ]
  {f : Reader E} {N : Ω → E} {μ : State} {u : ℝ≥0} {J : ℕ}

variable [F.IsComplete P] [F.IsRightContinuous]
    {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q]
    {W : ℝ≥0 → Ξ → ℝ}


def InitialMean (p : Trial P F q H a K A h) (δ : Ω → State)
    (W : ℝ≥0 → Ξ → ℝ) (Q : Measure Ξ) (J : ℕ) : Prop :=
  ∀ᵐ w ∂P.restrict p.cut, P[p.mass 2 | F p.t] w =
    ∫ y, survival W Q J ((2-p.t : ℝ≥0) : ℝ) K q y ∂centered p.x (δ w).toMeasure

theorem initial (exit : ExitData p X θ id δ b) (hb : 0 < b) (hA : 0 ≤ A)
    (prof : ∀ᵐ w ∂P.restrict p.cut, Profile p.x k A h (δ w) (X p.t w))
    (mean : InitialMean p δ W Q J) (hj : h = s J) :
    Start P (filtration p) (upper p) (killed p) p.cut
      (fun w => centered p.x (normalizeExit (δ w))) W Q J (2-p.t) K q A := by
  have md := F.le _ _ p.mc
  have hh : 0 < h := hj.symm ▸ s_pos J
  have h0 : filtration p 0 = F p.t := congrArg F (init p)
  filter_upwards [exit.off,exit.initial,(ae_restrict_iff' md).mp prof,
    (ae_restrict_iff' md).mp exit.size,(ae_restrict_iff' md).mp mean] with w off hi hp hs hm
  simp only [upper,killed,Function.comp_apply,init,term,h0]
  refine ⟨off,fun hw => ?_⟩
  rw [indicator_of_mem hw] at hi
  have hpos : 0 < total (δ w) :=
    (mul_pos hb (Real.rpow_pos_of_pos hh a)).trans_le (hs hw).1
  obtain ⟨pr,sm,four⟩ := normalized_exit hpos (hp hw).1
  have trans : Measurable (fun z : ℝ => z-p.x) := measurable_id.sub measurable_const
  have pr' : IsProbabilityMeasure (centered p.x (normalizeExit (δ w))) := by
    refine ⟨?_⟩
    rw [centered,Measure.map_apply trans
      MeasurableSet.univ,preimage_univ,pr.measure_univ]
  obtain ⟨it,bd⟩ := fourth_bound hA four
  refine ⟨hpos.le.trans_eq hi.symm,pr',it,bd.trans_eq (congrArg (fun r : ℝ => A*r^2) hj),?_⟩
  rw [hm hw,hi,sm,centered,Measure.map_smul _ trans.aemeasurable,
    integral_smul_measure,ENNReal.toReal_ofReal hpos.le]
  rfl

theorem same (exit : ExitData p X θ id δ b) (hj : h = s J) :
    elapsed p X θ id (R⁻¹/2) R (2-p.t) =ᵐ[P]
      tube (killed p) (upper p) (fun v => floorAt J H R v / 2) R (2-p.t) := by
  filter_upwards [exit.matching] with w hw
  constructor <;> intro he v hv <;> have hx := he v hv <;>
    simp only [killed,upper,Function.comp_apply,before p hv,hw v hv,hj,floorAt] at hx ⊢
  · exact ⟨(show R⁻¹ * (s J + (v:ℝ))^H / 2 =
      R⁻¹/2 * (s J + (v:ℝ))^H by ring).trans_le hx.1,hx.2⟩
  · exact ⟨(show R⁻¹/2 * (s J + (v:ℝ))^H =
      R⁻¹ * (s J + (v:ℝ))^H / 2 by ring).trans_le hx.1,hx.2⟩

theorem positive_cut (exit : ExitData p X θ id δ b)
    (ord : OrderedRestart P F p.t p.cut μ X θ id N ρ f)
    (fresh : Fresh P (F p.t) N ρ) (mf : Measurable f)
    (rc : Right P p.t 2 p.mass)
    (prof : ∀ᵐ w ∂P.restrict p.cut, Profile p.x k A h (δ w) (X p.t w))
    (hW : IsBrownianReal W Q) (mean : InitialMean p δ W Q J)
    (hj : h = s J) (hb : 0 < b) (hA : 0 ≤ A)
    (hq : 2 < q) (hk : 0 < K) (hR : 0 < R)
    (loss : lossBound J K q A ≤ 1/8)
    (early : ∀ᵐ w ∂P.restrict p.cut, EarlyBound ρ f (exitAt p.cut X p.t θ w)
      (exitAt p.cut X p.t id w) (gapAt p.cut X p.t θ id 0 w) J H R (2-p.t)) :
    LowerAt p X θ (R⁻¹/2) R (R⁻¹/2) := by
  letI := complete p
  have hu : (2:ℝ≥0)-p.t ≤ 2 := tsub_le_self
  have h₀ : 0 < floorAt J H R (2-p.t) / 2 := by
    unfold floorAt
    have hp := s_pos J
    positivity
  have hs := initial exit hb hA prof mean hj
  have h8 := eighth hW hq hk loss (mart p) (super p) (pos p _) hs
  have hg := conditional_growth exit ord fresh mf hR early
  obtain ⟨ms,h⟩ := transfer (mart p) (super p) le_rfl hu (upper_rc exit ord)
    (right p rc) (p.mn _ (inside p 2)) (p.mn _ (inside p _)) (p.dom _ (inside p _))
    (floor_cont J H R) hR h₀ le_rfl hg h8
  have h0 : filtration p 0 = F p.t := congrArg F (init p)
  have h2 : filtration p (2-p.t) = F 2 := congrArg F (term p)
  rw [h0] at h
  rw [h2] at ms
  have he := same (R:=R) exit hj
  refine ⟨Filtration.IsComplete.measurableSet_of_ae_eq (μ:=P) ms he,?_⟩
  have eq := condExp_congr_ae (m:=F p.t) (indicator_ae_eq_of_ae_eq_set
    (f:=fun _ => (1:ℝ)) he)
  filter_upwards [exit.matching,h,eq] with w hw h1 h2
  have ez := hw 0 bot_le
  rw [zero_add] at ez
  have top := h1.1
  rw [upper,Function.comp_apply,init,ez] at top
  exact (show R⁻¹/2 * gapAt p.cut X p.t θ id 0 w =
    gapAt p.cut X p.t θ id 0 w / 2 / R by ring).trans_le (top.trans_eq h2.symm)

#print axioms initial
#print axioms same
#print axioms positive_cut
end DS5.Cut
