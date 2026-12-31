import Unified.DotTakeover.Ancestor.BiasedBridgeTail

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.TerminalInterval
open Unified.Local17.Physical (powerIndex)
open SHEUnified.Group12.Count (miss count weighted_high_count)
open scoped NNReal ENNReal
namespace Unified.AncestorGridTail
universe v

theorem falls_at {S : Type*} [MeasurableSpace S]
    {σ η : S → State} (mσ : Measurable σ) (mη : Measurable η)
    (l k : ℝ) {h : ℝ≥0} (hh : 0 < h) (y : ℝ) :
    Measurable (fun q => falls l k h y (σ q) (η q)) := by
  let B : Set S := {q | level k h y (η q) < l * level k (2*h) y (σ q)}
  have mb : MeasurableSet B := measurableSet_lt ((level_meas k hh y).comp mη)
    (measurable_const.mul ((level_meas k (show 0 < 2*h by positivity) y).comp mσ))
  exact (show Measurable (fun _ : S => (1:ℝ)) from measurable_const).indicator mb

section Cuts

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ p C l : ℝ} {d : ClockRoot.Driver P F α} {b : Strong.Fixed α}
    {μ ν : State} {X Y : Paths.Process Ω} {u z : Paths.Field Ω} {s h : ℝ≥0}

/-- Apply the decreasing Borel inequality to the fixed lower start.
    The threshold is allowed to depend on that start. -/
theorem ordered_tail (a : RootAux.Admissible α γ) (tail : OrdinaryTail.{v} α γ l p C)
    (x : SchemePath d b.scheme γ μ X u) (yPath : SchemePath d b.scheme γ ν Y z)
    (hle : ν.toMeasure ≤ μ.toMeasure) (hh : 0 < h) (y : ℝ) :
    (∫ w, massDifference X Y w h * falls l (powerIndex α γ) h y ν (Y h w) ∂P) ≤
      ((μ.mass:ℝ) - ν.mass) * TerminalInterval.bound C p (powerIndex α γ) (2*h) y ν := by
  let δ : State := ⟨μ.toMeasure - ν.toMeasure, inferInstance⟩
  have e : ν + δ = μ := by
    rw [add_comm]
    exact FiniteMeasure.toMeasure_injective (Measure.sub_add_cancel_of_le hle)
  have x' : SchemePath d b.scheme γ (ν+δ) X u := by rw [e]; exact x
  have ho := Strong.pathwise_order (d:=d) (b:=b) yPath x hle
  let k := powerIndex α γ
  have mf : Measurable (falls l k h y ν) :=
    measurable_const.indicator (measurableSet_lt (level_meas k hh y) measurable_const)
  have corr := Actual35.orderOne.{v} a (d:=d) (b:=b) (σ₀:=ν) (ν:=δ) (u:=u) (v:=z) x' yPath ho h hh
    (falls l k h y ν) mf (fun η => (falls_range l k h y ν η).1)
    ⟨1,fun η => (falls_range l k h y ν η).2⟩ (falls_down l k hh y ν)
  have eq := mass_increment ν δ
  rw [e] at eq
  rw [eq]
  exact corr.trans (mul_le_mul_of_nonneg_left
    (tail (d:=d) (b:=b.scheme) (σ:=ν) (z:=z) yPath h hh y) (NNReal.coe_nonneg _))

variable {E : Type} [MeasurableSpace E] {ρ : Measure E} [IsProbabilityMeasure ρ]
    {f : Strong.Reader E} {R N : Ω → E}

def readMiss (f : Strong.Reader E) (l k : ℝ) (h : ℝ≥0) (y : ℝ)
    (q : (State × State) × E) : ℝ :=
  ((((f (q.1.1,q.2)).val h).mass : ℝ) - ((f (q.1.2,q.2)).val h).mass) *
    falls l k h y q.1.2 ((f (q.1.2,q.2)).val h)

theorem readMiss_meas (mf : Measurable f) (l k : ℝ) (hh : 0 < h) (y : ℝ) :
    Measurable (readMiss f l k h y) := by
  have m1 : Measurable (fun q : (State × State) × E => (f (q.1.1,q.2)).val h) :=
    (measurable_pi_apply h).comp (measurable_subtypeVal.comp
      (mf.comp (measurable_fst.fst.prodMk measurable_snd)))
  have m2 : Measurable (fun q : (State × State) × E => (f (q.1.2,q.2)).val h) :=
    (measurable_pi_apply h).comp (measurable_subtypeVal.comp
      (mf.comp (measurable_fst.snd.prodMk measurable_snd)))
  have mp := falls_at measurable_fst.snd m2 l k hh y
  unfold readMiss
  exact ((TerminalInterval.mass_meas.comp m1).sub (TerminalInterval.mass_meas.comp m2)).mul mp

omit [IsProbabilityMeasure ρ] in
theorem readMiss_bound (a : RootAux.Admissible α γ) (tail : OrdinaryTail.{v} α γ l p C)
    (r : Readers d b γ s ρ f R N) (hle : ν.toMeasure ≤ μ.toMeasure)
    (hh : 0 < h) (y : ℝ) :
    (∫ e, readMiss f l (powerIndex α γ) h y ((μ,ν),e) ∂ρ) ≤
      ((μ.mass:ℝ) - ν.mass) * TerminalInterval.bound C p (powerIndex α γ) (2*h) y ν := by
  obtain ⟨u,x⟩ := r.actual μ
  obtain ⟨z,yPath⟩ := r.actual ν
  have mf : Measurable (fun e => readMiss f l (powerIndex α γ) h y ((μ,ν),e)) :=
    (readMiss_meas r.measurable l _ hh y).comp (measurable_const.prodMk measurable_id)
  rw [← r.base.map_eq, integral_map r.base.measurable.aemeasurable mf.aestronglyMeasurable]
  exact ordered_tail (d:=d) (b:=b) a tail x yPath hle hh y

theorem cond_miss (a : RootAux.Admissible α γ) (tail : OrdinaryTail.{v} α γ l p C)
    (r : Readers d b γ s ρ f R N)
    (x : SchemePath d b.scheme γ μ X u) (yPath : SchemePath d b.scheme γ ν Y z)
    (hle : ν.toMeasure ≤ μ.toMeasure) (hh : 0 < h) (y : ℝ) :
    P[fun w => massDifference X Y w (s+h) *
        falls l (powerIndex α γ) h y (Y s w) (Y (s+h) w) | F s] ≤ᵐ[P]
      fun w => massDifference X Y w s *
        TerminalInterval.bound C p (powerIndex α γ) (2*h) y (Y s w) := by
  let k := powerIndex α γ
  let Z := fun w => (X s w,Y s w)
  have ax := (weak_data (d:=d) (b:=b.scheme) x).adapted
  have ay := (weak_data (d:=d) (b:=b.scheme) yPath).adapted
  have mz : Measurable[F s] Z := (ax s).prodMk (ay s)
  have mc := readMiss_meas r.measurable l k hh y
  have he : (fun w => massDifference X Y w (s+h) * falls l k h y (Y s w) (Y (s+h) w)) =ᵐ[P]
      fun w => readMiss f l k h y (Z w,N w) := by
    filter_upwards [r.restart x,r.restart yPath] with w h1 h2
    simp only [readMiss,Z,massDifference,h1 h,h2 h]
  have mp := falls_at ((ay s).mono (F.le s) le_rfl)
    ((ay (s+h)).mono (F.le _) le_rfl) l k hh y
  have mi : Integrable (fun w => massDifference X Y w (s+h) *
      falls l k h y (Y s w) (Y (s+h) w)) P :=
    ((gap_martingale (d:=d) (b:=b) x yPath).integrable (s+h)).mul_bdd
      mp.aestronglyMeasurable (ae_of_all _ fun w => falls_norm l k h y (Y s w) (Y (s+h) w))
  have hcond := (condExp_congr_ae (m:=F s) he).trans
    (after_integral (F.le s) mz r.future r.past mc (mi.congr he))
  have ho := Strong.pathwise_order (d:=d) (b:=b) yPath x hle
  filter_upwards [hcond,ho] with w hw hw'
  exact hw.trans_le (readMiss_bound a tail r (hw' s) hh y)

/-- The actual earlier and later lower states are read on the original driver.
    The likelihood projection never divides by the random mass at the cut. -/
theorem biased_miss (a : RootAux.Admissible α γ) (tail : OrdinaryTail.{v} α γ l p C)
    (hC : 0 < C) (hp : 0 < p)
    (x : SchemePath d b.scheme γ (μ+ν) X u) (yPath : SchemePath d b.scheme γ μ Y z)
    (hm : 0 < (ν.mass : ℝ)) (hh : 0 < h) (ht : s+h ≤ 2) (y : ℝ) :
    let k := powerIndex α γ
    let Q := Bias.law P (ratio X Y ν.mass) 2
    IsProbabilityMeasure Q ∧
      Q[miss l (fun w => Laplace30.heatLevel y (2*h : ℝ≥0) k (Y s w))
        (fun w => Laplace30.heatLevel y h k (Y (s+h) w)) | F s] ≤ᵐ[Q]
        fun w => C * (1 + Laplace30.heatLevel y (2*h : ℝ≥0) k (Y s w)) ^ (-p) := by
  let k := powerIndex α γ
  let δ : ℝ := ν.mass
  have dx := weak_data (d:=d) (b:=b.scheme) x
  have dy := weak_data (d:=d) (b:=b.scheme) yPath
  have ho := Strong.pathwise_order (d:=d) (b:=b) yPath x (lower_le μ ν)
  have nn := ratio_nonneg ho hm
  have one : ∀ᵐ w ∂P, ratio X Y δ 0 w = 1 := by
    filter_upwards [dx.initial,dy.initial] with w hw hw'
    rw [ratio,massDifference,hw,hw',mass_increment,div_self hm.ne']
  have M := gap_martingale (d:=d) (b:=b) x yPath
  have mart : Martingale (ratio X Y δ) F P := by
    have e : ratio X Y δ = δ⁻¹ • (fun t w => massDifference X Y w t) := by
      funext t w
      simp only [ratio,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
    rw [e]
    exact M.smul _
  obtain ⟨E,mE,ρ,hρ,f,R,N,r⟩ := readers d b a s
  let _ : MeasurableSpace E := mE
  have _ : IsProbabilityMeasure ρ := hρ
  have read := cond_miss a tail r x yPath (lower_le μ ν) hh y
  have ma : Measurable[F (s+h)] (fun w => falls l k h y (Y s w) (Y (s+h) w)) :=
    @falls_at Ω (F (s+h)) (Y s) (Y (s+h)) ((dy.adapted s).mono (F.mono le_self_add) le_rfl)
      (dy.adapted (s+h)) l k h hh y
  exact bias_of_cond_gap mart nn one M.integrable hm le_self_add ht ma
    ((bound_meas C p k (show 0 < 2*h by positivity) y).comp (dy.adapted s))
    (fun w => falls_norm l k h y (Y s w) (Y (s+h) w))
    (fun w => bound_norm hC hp k (2*h) y (Y s w)) read

end Cuts

end Unified.AncestorGridTail
end
