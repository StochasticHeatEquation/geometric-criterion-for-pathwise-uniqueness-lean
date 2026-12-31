import Actual.Prelimit
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Limit
open Stable
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
variable {E : Type*} [MeasurableSpace E] [MetricSpace E] [SecondCountableTopology E] [BorelSpace E]
    {read : E → ℝ≥0 → ℝ → ℝ≥0} {X : ∀ n, Ωn n → E} {Z : Ω → E} {idx : Record}
    {Dn : ∀ n, Ωn n → ArrayR} {A : Ω → ArrayR} {k : ℕ → ℕ} {a γ : ℝ}
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    {u : ∀ n, Paths.Field (Ωn n)} {δ : Index} {B : ∀ n, MarkedPRM δ (Pn n) (Fn n)}
    {H : ℝ≥0 → Test → Ω → ℝ}

/-- Generic weak-limit argument with the observed finite sums, original
filtrations and an independently checked error estimate at the limit. -/
theorem law_of_accurate (L : ∀ n, Layer δ (k n)) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hw : ∀ n, ScaleBound δ (weight (L n)) a C)
    (hk : Tendsto k atTop atTop) (b : Scheme a) (h : Admissible a γ)
    (hr : Coords read) (hx : ∀ n, represents (Pn n) read (X n) (u n))
    (hu : ∀ n, Paths.PredictableField (Fn n).predictable (u n))
    (hd : ∀ n, Recorded (Pn n) idx (Dn n) (fun ω => select (L n) ((B n).N ω))
      (select (L n) (intensity δ)))
    (law : TendstoInDistribution (fun n ω => (X n ω,Dn n ω)) atTop (fun ω => (Z ω,A ω)) Pn P)
    (hz : ∀ (N : ℕ) g, Good g → Measurable (H N g))
    (lim : ∀ (N : ℕ) g, Good g → ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0∞, 0 < η → ∃ d : ℝ≥0∞,
      0 < d ∧ Accurate P idx b γ g read N Z A (H N g) (target b γ g read) ε η d) :
    ApproxLaw Pn P X Z Dn A (fun n => pre (B n) (L n) b γ (u n)) H := by
  intro N _ g hg ht
  refine transport law (fun n => (pre_meas _ _ _ h hg ht (hu n)).aemeasurable)
    (hz N g hg).aemeasurable idx b h hg hr N hk ?_ (lim N g hg)
  intro ε hε η hη
  obtain ⟨d,hd0,hd'⟩ := modulus_small (zero_lt_one.trans h.lower) hC hε hη
  exact ⟨d,hd0,fun n =>
    pre_accurate (L n) (hd n) b h hg ht hr (hx n) (hu n) hC (hw n) hε hd'⟩

variable {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {v : Paths.Field Ω} {α : Index} {D : MarkedPRM α P F}

def positive (z : ℝ) := max z 0

def StableRecord (D : MarkedPRM α P F) (idx : Record) (A : Ω → ArrayR) :=
  ∀ m c, 2 ≤ c.1 → ∃ I, Compensated D (atom positive m c (fun _ => 1)) I ∧
    ∀ᵐ ω ∂P, I (stop m c) ω = A ω (idx m c)

theorem stable_array (h : StableRecord D idx A) : JumpArray D positive idx A := by
  intro m c hc
  obtain ⟨I,hi,hI⟩ := h m c hc
  refine ⟨I,hi,?_⟩
  intro T ht
  have hu := hi.after (stop m c)
  have hz : (futureSet (stop m c) (univ : Set Ω)).indicator (atom positive m c (fun _ => 1)) = 0 := by
    funext z
    by_cases hx : stop m c < z.2.1
    · have he : ((z.2.1:ℝ),z.2.2.1) ∉ tile m c := fun h0 =>
        hx.not_ge ((tile_eq hc _ _).mp h0).1.2
      simp [futureSet,hx,atom,lift,he]
    · simp [futureSet,hx]
  rw [hz] at hu
  filter_upwards [hu.unique (Compensated.zero D),hI] with ω hw hω
  exact (sub_eq_zero.mp (show I T ω - I (stop m c) ω = 0 by
    simpa only [min_eq_left ht,Pi.zero_apply] using hw T)).trans hω

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem target_borel (b : Scheme a) (h : Admissible a γ) {g : Test} (hg : Good g)
    (hv : Paths.PredictableField F.predictable v) (ω : Ω) :
    Measurable (target b γ g (slices v) ω) :=
  measurable_of_tendsto_metrizable (fun n => measurable_part b γ hg hv n ω)
    (tendsto_pi_nhds.mpr (pt_conv b h.pos ω))

theorem stable_approx (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (b : Scheme α.val) (h : Admissible α.val γ)
    (hr : Coords read) (hx : ∀ n, represents (Pn n) read (X n) (u n))
    (hu : ∀ n, Paths.PredictableField (Fn n).predictable (u n))
    (B : ∀ n, MarkedPRM α (Pn n) (Fn n))
    (hd : ∀ n, Recorded (Pn n) idx (Dn n) (fun ω => select (truncated α (hp n)) ((B n).N ω))
      (select (truncated α (hp n)) (intensity α)))
    (hz : represents P read Z v) (hv : Paths.PredictableField F.predictable v)
    (ha : StableRecord D idx A)
    (hi : ∀ g, Good g → Compensated D (timeMarkField 1 (amplitude b γ v) g)
      (fun t => H t g) ∧ Adapted F (fun t => H t g))
    (law : TendstoInDistribution (fun n ω => (X n ω,Dn n ω)) atTop (fun ω => (Z ω,A ω)) Pn P) :
    ApproxLaw Pn P X Z Dn A (fun n => pre (B n) (truncated α (hp n)) b γ (u n)) H := by
  refine law_of_accurate (B:=B) (fun n => truncated α (hp n)) (BridgeScale.C_lt_top α).ne
    (fun n => truncated_scale α (hp n)) hk b h hr hx hu hd law
    (fun N g hg => ((hi g hg).2 N).mono (F.le _) le_rfl) ?_
  intro N g hg ε he η hη
  obtain ⟨d,hd,ht⟩ := modulus_small (zero_lt_one.trans h.lower) (BridgeScale.C_lt_top α).ne he hη
  have hI : Compensated D (lift positive (target b γ g (slices v))) (fun t => H t g) := by
    convert (hi g hg).1 using 1
    funext z
    cases b <;> simp [lift,positive,target,timeMarkField,slices,finalValue,amplitude]
  exact ⟨d,hd,change_paths b γ g hr hz hv (Or.inr ⟨rfl,rfl⟩)
    (jump_accurate (measurable_id.max measurable_const) (BridgeScale.C_lt_top α).ne
      (fun x => (BridgeScale.cost_scale α x).le) (stable_array ha) b h hg hv
      (target_borel b h hg hv) hI EventuallyEq.rfl he ht)⟩

end SHEClosed.Actual.Limit
