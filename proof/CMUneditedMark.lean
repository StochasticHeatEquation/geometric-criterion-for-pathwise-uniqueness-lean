import CMFrozenMark
import CMBandPull

/-! Boxed moment bounds under the original physical intensity, using
the true pre-edit reader. No conditional moment assumption. -/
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
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
  Strong.cad_standard
open SHEUnified.Group22.PathReader (fromPath fromPath_measurable leftDensity reader
  samples_limit cellRead_limit)
open DotCM.Mix (Data0 frozenField atCutField CutBounds boxPower)
open DS5.Freeze (Averaged)
open DS5.Physical (HeatBox)
open Unified.Local17
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {γ q l L H : ℝ} {b : Strong.Fixed a.val} {ρ : Measure MarkedData} [IsProbabilityMeasure ρ]
    {K : Strong.Laws MarkedData} [IsMarkovKernel K] {r : Strong.Reader MarkedData}
    {w : MarkedData → ℝ}

variable [F.IsComplete P] [F.IsRightContinuous] (D : MarkedPRM a P F)

omit [IsProbabilityMeasure ρ] in
set_option maxHeartbeats 2100000 in
theorem unedited_mark_band (ha : RootAux.Admissible a.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=a) b.regular γ) ρ K r)
    (heat : HeatBox L l H) (hl : 0 < l) (hl' : l ≤ H)
    (hq : 1 ≤ q) (hq' : q < a.val) (μ : Strong.State) (s : ℝ≥0) (hh : 0 < h)
    (mw : Measurable[markPast D s] w) (x : ℝ) (hc : 1 < c)
    (box : ∀ᵐ ω ∂P, 0 < w (fullArray D .all ω) →
      Physical.focus h (Physical.powerIndex a.val γ) x
        (atState r μ s (fullArray D .all ω)) ∈ Local18.box L) :
    let k := Physical.powerIndex a.val γ
    bandInput (actualBand a s hh x hc) P F s {ω | 0 < w (fullArray D .all ω)}
      (ordinaryAt D r μ w h k) q l (boxPower a.val γ q L) := by
  intro k
  let Z := fullArray (fresh D s) .all
  let g := fun ω => (atState r μ s (fullArray D .all ω),w (fullArray D .all ω))
  let u := markCode r h k x
  let v := atCutField u Z g
  let E := {ω | 0 < w (fullArray D .all ω)}
  have mz : Measurable Z := fullArray_meas_filtered (fresh D s) .all
  have mg : Measurable[F s] g :=
    ((state_known D (b:=b) ha hr μ s).comp (mark_known D s)).prodMk
      (mw.comp (mark_known D s))
  have mu : Measurable u := markCode_meas hr.measurable h k x
  have mv : Measurable v :=
    mu.comp ((((mg.mono (F.le s) le_rfl).prodMk mz).comp measurable_fst).prodMk measurable_snd)
  obtain ⟨hi,restart⟩ := fresh_read D (b:=b) ha hr μ s
  have off (ω : Ω) (hn : ω ∉ E) : frozenField u Z (g ω) = 0 := by
    funext p
    exact ite_eq_right (show ¬ 0 < (g ω).2 from hn)
  have bd : CutBounds P F s E v q l (boxPower a.val γ q L) := by
    refine DotCM.Mix.cut_pair mg mz hi mu (markCode_nonneg _ _ _ _)
      hl.le hl' (DotCM.Mix.boxPower_nonneg _ _ _ _) (zero_lt_one.trans_le hq) off ?_
    filter_upwards [box] with ω he hE
    exact marked_box_fixed (fresh D s) (b:=b) ha hr heat hq hq' hh x (g ω) hE (he hE)
  apply band_unedited hh x hc (ordinary_meas D (b:=b) ha hr μ mw h k) mv bd
  filter_upwards [restart] with ω he
  intro p hp
  let z := r (μ,fullArray D .all ω)
  change (if 0 < (g ω).2 then (h:ℝ)^(-k) *
    (fromPath (s+h*p.1) z.val (x+Real.sqrt h*p.2.1) : ℝ) else 0) =
    (if 0 < (g ω).2 then (h:ℝ)^(-k) *
    (fromPath (h*p.1) (r ((g ω).1,Z ω)).val (x+Real.sqrt h*p.2.1) : ℝ) else 0)
  rw [left_at_cut z s (mul_pos hh hp),show Strong.tail s z = r ((g ω).1,Z ω) from he]

end DotCM.Gate
#check @DotCM.Gate.unedited_mark_band
#print axioms DotCM.Gate.unedited_mark_band
