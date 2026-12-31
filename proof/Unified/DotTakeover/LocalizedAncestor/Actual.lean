import Unified.DotTakeover.LocalizedAncestor.Mass
import Unified.Laplace30.SchemeLaw
import Unified.Local16.StrongOrderActual
import Unified.DotTakeover.Survival.G19CGap
import CriticalZoom

/-! Measurability and Fubini for the original mass-biased pair.
All times use the same versions, which agree simultaneously almost surely. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace Unified.DotTakeover.LocalizedAncestor
set_option maxHeartbeats 800000

open Unified.Local16
variable {Ω : Type*} [m : MeasurableSpace Ω]
    {P Q : Measure Ω} {X Y Z : Paths.Process Ω}

def Joint (X : Paths.Process Ω) : Prop :=
  Measurable (fun p : Ω × ℝ => X p.2.toNNReal p.1)

def Regular (Q : Measure Ω) (X Y : Paths.Process Ω) : Prop :=
  ∃ V W : Paths.Process Ω, Joint V ∧ Joint W ∧
    ∀ᵐ ω ∂Q, ∀ v, V v ω = Y v ω ∧ W v ω = gapState X Y v ω

theorem from_dynamics [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {d : ClockRoot.Driver P F α} {b : Strong.Fixed α}
    {μ ν : State} {u v : Paths.Field Ω}
    (hx : SchemePath d b.scheme γ (μ+ν) X u)
    (hy : SchemePath d b.scheme γ μ Y v)
    (hν : 0 < Laplace30.mass ν) :
    let Q := Bias.law P (ratio X Y (Laplace30.mass ν)) 2
    IsProbabilityMeasure Q ∧ Regular Q X Y := by
  intro Q
  have ho := Strong.pathwise_order (b:=b) hy hx
    (by rw [FiniteMeasure.toMeasure_add]; exact Measure.le_add_right le_rfl)
  have xp := Laplace30.scheme_data hx
  have yp := Laplace30.scheme_data hy
  have mg := gap_adapted xp.adapted yp.adapted ho
  have cg : ∀ᵐ ω ∂P, IsCadlag (fun t => gapState X Y t ω) := by
    filter_upwards [xp.cadlag,yp.cadlag,ho] with ω cx cy le
    apply SHEUnified.Group19.gap_cadlag cx cy
    intro t
    rw [add_comm]
    exact FiniteMeasure.toMeasure_injective (Measure.sub_add_cancel_of_le (le t)).symm
  obtain ⟨V,mV,cV,eV⟩ := SHEClosed.Conditional.cadlag_version P Y
    (fun t => yp.adapted.measurable) yp.cadlag
  obtain ⟨W,mW,cW,eW⟩ := SHEClosed.Conditional.cadlag_version P (gapState X Y)
    (fun t => mg.measurable) cg
  have ac : Q ≪ P := withDensity_absolutelyContinuous _ _
  refine ⟨(Laplace30.scheme_ratio hx hy ho hν).2.2.2,V,W,
    CriticalGeometry.measurePathJoint V mV cV,CriticalGeometry.measurePathJoint W mW cW,?_⟩
  filter_upwards [eV.filter_mono ac.ae_le,eW.filter_mono ac.ae_le] with ω a b t
  exact ⟨a t,b t⟩

def cut (h t : ℝ) := (t-h).toNNReal

def raw (Q : Measure Ω) (Y Z : Paths.Process Ω) (h r s B : ℝ) (p : ℝ × ℝ) :=
  ∫ ω, read (Y (cut h p.1) ω) (Z (cut h p.1) ω) r s B p.2 ∂Q

def mean (Q : Measure Ω) (X Y : Paths.Process Ω) (h r s B : ℝ) :=
  raw Q Y (gapState X Y) h r s B

def event (Y : Paths.Process Ω) (h s B t x : ℝ) : Set Ω :=
  {ω | HeatStart.evolve (Y (cut h t) ω) s x ≤ B}

theorem mean_eq (Q : Measure Ω) (X Y : Paths.Process Ω) (h r s B t x : ℝ) :
    mean Q X Y h r s B (t,x) =
      ∫ ω, (event Y h s B t x).indicator
        (fun w => (normalized X Y (cut h t) ((Metric.ball x r).indicator 1) w).toReal) ω ∂Q := by
  unfold mean raw
  apply integral_congr_ae
  filter_upwards with ω
  by_cases hw : HeatStart.evolve (Y (cut h t) ω) s x ≤ B <;>
    simp [event,read,window,hw,measureReal_def,profile_normalized X Y _ _ measurableSet_ball]

theorem raw_version {V W : Paths.Process Ω}
    (he : ∀ᵐ ω ∂Q, ∀ v, V v ω = Y v ω ∧ W v ω = gapState X Y v ω)
    (h r s B : ℝ) : mean Q X Y h r s B = raw Q V W h r s B := by
  funext p
  apply integral_congr_ae
  filter_upwards [he] with ω he'
  rw [(he' _).1,(he' _).2]

theorem mean_meas [IsFiniteMeasure Q] (hr : Regular Q X Y) (h r s B : ℝ) :
    Measurable (mean Q X Y h r s B) := by
  obtain ⟨V,W,mV,mW,he⟩ := hr
  rw [raw_version he]
  have mt : Measurable (fun p : (ℝ × ℝ) × Ω => (p.2,p.1.1-h)) :=
    measurable_snd.prodMk (measurable_fst.fst.sub measurable_const)
  unfold Joint at mV mW
  exact ((read_meas (mV.comp mt) (mW.comp mt) measurable_fst.snd r s B).stronglyMeasurable.integral_prod_right'
    (ν:=Q)).measurable

theorem mean_nonneg (Q : Measure Ω) (X Y : Paths.Process Ω) (h r s B : ℝ) (p : ℝ × ℝ) :
    0 ≤ mean Q X Y h r s B p :=
  integral_nonneg fun _ => (read_range _ _ _ _ _ _).1

theorem mean_int [IsProbabilityMeasure Q] (hr : Regular Q X Y)
    (h r s B : ℝ) (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] :
    Integrable (mean Q X Y h r s B) μ := by
  refine Integrable.of_bound (mean_meas hr h r s B).aestronglyMeasurable 1
    (ae_of_all _ fun p => ?_)
  unfold mean raw
  refine norm_integral_le_of_norm_le_const (C:=1) ?_ |>.trans ?_
  · filter_upwards with ω
    rw [Real.norm_of_nonneg (read_range _ _ _ _ _ _).1]
    exact (read_range _ _ _ _ _ _).2
  · simp

def space (d : ℝ) : Measure ℝ := volume.restrict (centers d)
instance (d : ℝ) : IsFiniteMeasure (space d) := by unfold space centers; infer_instance

theorem raw_exchange [IsFiniteMeasure Q] (mY : Joint Y) (mZ : Joint Z) (d h r s B t : ℝ) :
    let a := fun ω => ∫ x in centers d, read (Y (cut h t) ω) (Z (cut h t) ω) r s B x
    Integrable a Q ∧ (∫ x in centers d, raw Q Y Z h r s B (t,x)) = ∫ ω, a ω ∂Q := by
  intro a
  let f (x : ℝ) (ω : Ω) := read (Y (cut h t) ω) (Z (cut h t) ω) r s B x
  have ms : Measurable (fun p : ℝ × Ω => (p.2,t-h)) :=
    measurable_snd.prodMk measurable_const
  unfold Joint at mY mZ
  have mf : Measurable (Function.uncurry f) :=
    read_meas (mY.comp ms) (mZ.comp ms) measurable_fst r s B
  have hf : Integrable (Function.uncurry f) ((space d).prod Q) := by
    refine Integrable.of_bound mf.aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
    unfold Function.uncurry f
    rw [Real.norm_of_nonneg (read_range _ _ _ _ _ _).1]
    exact (read_range _ _ _ _ _ _).2
  exact ⟨hf.integral_prod_right, integral_integral_swap (f:=f) hf⟩

theorem mean_move [IsFiniteMeasure Q] (hr : Regular Q X Y) {h D T L u C k : ℝ}
    (hh : 0 < h) (hu : 0 < u) (he : h = D*u)
    (ht : 1 ≤ T) (hd : 2*T ≤ D) (hl : 0 < L)
    (hs : (L+1)*Real.sqrt h ≤ 1) (t : ℝ) :
    (∫ y in centers 1, mean Q X Y h (L*Real.sqrt h) h (C*h^k) (t,y)) ≤
      spread D L * ∫ x in centers 2,
        mean Q X Y h (Real.sqrt u) (T*u) (threshold D L C k * u^k) (t,x) := by
  obtain ⟨V,W,mV,mW,eq⟩ := hr
  simp_rw [raw_version eq]
  obtain ⟨i₁,e₁⟩ := raw_exchange (Q:=Q) mV mW 1 h (L*Real.sqrt h) h (C*h^k) t
  obtain ⟨i₂,e₂⟩ := raw_exchange (Q:=Q) mV mW 2 h (Real.sqrt u) (T*u)
    (threshold D L C k * u^k) t
  rw [e₁,e₂,← integral_const_mul]
  exact integral_mono i₁ (i₂.const_mul _) (fun _ => state_move _ _ hh hu he ht hd hl hs)

end Unified.DotTakeover.LocalizedAncestor
