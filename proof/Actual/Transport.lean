import Actual.Net
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.Limit
variable {E : Type*} [TopologicalSpace E] {read : E → ℝ≥0 → ℝ → ℝ≥0}
    {a γ : ℝ} {g : Test} {T : ℝ≥0}
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]

abbrev ArrayR := ℕ → ℝ
abbrev Record := ℕ → Node → ℕ

def productSum (idx : Record) (N K m : ℕ) (w : Plane → ℝ) (d : ArrayR) :=
  ∑ c ∈ grid N K m, coeff m c w * d (idx m c)

def proxy (idx : Record) (b : Scheme a) (γ : ℝ) (g : Test)
    (read : E → ℝ≥0 → ℝ → ℝ≥0) (N K m : ℕ) (z : E × ArrayR) : ℝ :=
  productSum idx N K m (part b γ g read K z.1) z.2

theorem proxy_cont (idx : Record) (b : Scheme a) (h : Admissible a γ)
    (hg : Good g) (hr : Coords read) (N K m : ℕ) :
    Continuous (proxy idx b γ g read N K m) :=
  continuous_finsetSum _ fun _ hc =>
    ((coeff_cont b h.pos h.sub.le h.lower.le h.low h.high hg hr hc).comp continuous_fst).mul
      ((continuous_apply _).comp continuous_snd)

/-- Simultaneous probability approximation from just the field law. -/
theorem simultaneous {E : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]
    {read : E → ℝ≥0 → ℝ → ℝ≥0} {X : ∀ n, Ωn n → E} {Z : Ω → E}
    (law : TendstoInDistribution X atTop Z Pn P) (b : Scheme a)
    (h : Admissible a γ) (hg : Good g) (hr : Coords read) (N : ℕ)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {d : ℝ≥0∞} (hd : 0 < d) :
    ∃ K m, (∀ᶠ n in atTop, Pn n {ω | d ≤ gap a N (part b γ g read (k n) (X n ω))
      (stencil b γ g read N K m (X n ω))} ≤ d) ∧
      P {ω | d ≤ gap a N (target b γ g read (Z ω)) (stencil b γ g read N K m (Z ω))} ≤ d := by
  obtain ⟨K,m,hKm⟩ := net (P.map Z) b h hg hr N hd hd
  let U := stencil b γ g read N K m
  let t := {x | d ≤ gap a N (target b γ g read x) (U x)}
  have hc (x) : Tendsto (fun y => gap a N (U y) (U x)) (𝓝 x) (𝓝 0) :=
    simple_cont b h.pos h.sub.le h.lower.le h.low h.high hg hr x N K m
  have ht : IsClosed t := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro x hx
    exact (gap_event h.lower.le (target_cont b h hg hr x N) (hc x) (lt_of_not_ge hx)).mono
      fun _ hy => not_le.mpr hy
  change (P.map Z) t < d at hKm
  rw [Measure.map_apply_of_aemeasurable law.aemeasurable_limit ht.measurableSet] at hKm
  refine ⟨K,m,?_,hKm.le⟩
  let s := fun n => {x | d ≤ gap a N (part b γ g read (k n) x) (U x)}
  have hl : limsup (fun n => Pn n (X n ⁻¹' s n)) atTop ≤ P (Z ⁻¹' t) := by
    apply moving_limsup law
    intro x hx
    have hj := joint_motion b h.pos h.sub.le h.lower.le h.low h.high hg hr x N
      (tendsto_snd (f:=(atTop : Filter ℕ))) (hk.comp tendsto_fst)
    exact (gap_event h.lower.le hj ((hc x).comp tendsto_snd) (lt_of_not_ge hx)).mono
      fun _ hy => not_le.mpr hy
  exact (eventually_lt_of_limsup_lt (hl.trans_lt hKm)).mono fun _ he => he.le

/-- A testable tail estimate on one sample space for a given tolerance. -/
def Accurate {U : Type*} [MeasurableSpace U] (μ : Measure U) (idx : Record)
    (b : Scheme a) (γ : ℝ) (g : Test) (read : E → ℝ≥0 → ℝ → ℝ≥0) (N : ℕ)
    (X : U → E) (D : U → ArrayR) (Y : U → ℝ) (w : E → Plane → ℝ)
    (ε : ℝ) (η d : ℝ≥0∞) :=
  ∀ K m, μ {ω | d ≤ gap a N (w (X ω)) (stencil b γ g read N K m (X ω))} ≤ d →
    μ {ω | ε < |Y ω - proxy idx b γ g read N K m (X ω,D ω)|} ≤ η

omit [TopologicalSpace E] in
theorem Accurate.mono {U : Type*} [MeasurableSpace U] {μ : Measure U} {idx : Record}
    {b : Scheme a} {N : ℕ} {X : U → E} {D : U → ArrayR} {Y : U → ℝ} {w : E → Plane → ℝ}
    {ε : ℝ} {η d d' : ℝ≥0∞}
    (h : Accurate μ idx b γ g read N X D Y w ε η d) (hd : d' ≤ d) :
    Accurate μ idx b γ g read N X D Y w ε η d' :=
  fun K m hm => h K m ((measure_mono fun _ he => hd.trans he).trans (hm.trans hd))

theorem transport {E : Type*} [MeasurableSpace E] [MetricSpace E] [SecondCountableTopology E] [BorelSpace E]
    {read : E → ℝ≥0 → ℝ → ℝ≥0} {X : ∀ n, Ωn n → E} {Z : Ω → E}
    {Dn : ∀ n, Ωn n → ArrayR} {D : Ω → ArrayR} {Y : ∀ n, Ωn n → ℝ} {Y' : Ω → ℝ}
    (law : TendstoInDistribution (fun n ω => (X n ω,Dn n ω)) atTop (fun ω => (Z ω,D ω)) Pn P)
    (hy : ∀ n, AEMeasurable (Y n) (Pn n)) (hz : AEMeasurable Y' P)
    (idx : Record) (b : Scheme a) (h : Admissible a γ) (hg : Good g) (hr : Coords read)
    (N : ℕ) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (fin : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0∞, 0 < η → ∃ d : ℝ≥0∞, 0 < d ∧ ∀ n,
      Accurate (Pn n) idx b γ g read N (X n) (Dn n) (Y n) (part b γ g read (k n)) ε η d)
    (lim : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0∞, 0 < η → ∃ d : ℝ≥0∞, 0 < d ∧
      Accurate P idx b γ g read N Z D Y' (target b γ g read) ε η d) :
    TendstoInDistribution (fun n ω => ((X n ω,Dn n ω),Y n ω)) atTop
      (fun ω => ((Z ω,D ω),Y' ω)) Pn P := by
  let := TopologicalSpace.metrizableSpaceMetric (E × ArrayR)
  apply graph_law law hy hz
  intro ε he η hη
  obtain ⟨d,hd,hn⟩ := fin ε he η hη
  obtain ⟨e,he',hl⟩ := lim ε he η hη
  have hlaw : TendstoInDistribution X atTop Z Pn P := law.continuous_comp continuous_fst
  obtain ⟨K,m,hK,hm⟩ := simultaneous hlaw b h hg hr N hk (lt_min hd he')
  exact ⟨_,proxy_cont idx b h hg hr N K m,hK.mono fun n h' =>
    ((hn n).mono (min_le_left d e)) K m h',hl.mono (min_le_right d e) K m hm⟩

end SHEClosed.Actual.Limit
