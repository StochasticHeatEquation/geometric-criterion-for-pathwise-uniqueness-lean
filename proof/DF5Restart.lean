import DF5Uniform

/-! The two compact sets differ. A physical box uses the wide 256·402
    moment before changing units. The deterministic rigidity theorem
    uses the 128 moment after the change of units. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CriticalGeometry.DF5

set_option maxHeartbeats 1200000


def spectralBox (L : ℝ) (ξ : FiniteMeasure ℝ) : Prop :=
  1/L ≤ heatMoment ξ 1 ∧ heatMoment ξ 128 ≤ L

theorem heat_bound {s t : ℝ} (hs : 0 < s) (le : s ≤ t) (ξ : FiniteMeasure ℝ) :
    heatMoment ξ s ≤ Real.sqrt t / Real.sqrt s * heatMoment ξ t := by
  have i : Integrable (heatKernel t) (ξ : Measure ℝ) := by
    simpa only [zero_sub,heatKernel_neg] using HeatStart.slice_integrable ξ (hs.trans_le le) 0
  unfold heatMoment
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => heatKernel_nonneg _ _)
    (i.const_mul _) (ae_of_all _ (kernelCompare hs le))

theorem heat_focus (ξ : FiniteMeasure ℝ) (k : ℝ) {r : ℝ} (hr : 0 < r) :
    heatMoment (focus 402 k 0 ξ) r = (402:ℝ)^(-k) * heatMoment ξ (402*r) := by
  change (∫ z, heatKernel r z ∂zoomLaw ξ 402 k 0) = _
  simpa only [zero_sub,heatKernel_neg,mul_zero,add_zero,HeatStart.evolve,heatMoment] using
    heatZoom ξ (by norm_num : (0:ℝ) < 402) hr k 0 0

theorem box_to_spectral {L : ℝ} (pL : 0 < L) (k : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ ξ, inBox L ξ → spectralBox R (focus 402 k 0 ξ) := by
  let d := (402:ℝ)^(-k)
  let c := Real.sqrt D₀ / Real.sqrt (402*128)
  have pd : 0 < d := by unfold d; positivity
  have pc : 0 < c := by unfold c D₀; positivity
  have ps : 0 < Real.sqrt 402 := by positivity
  let R := max (Real.sqrt 402 * L / d) (d * (c * L))
  have pR : 0 < R := lt_of_lt_of_le (by positivity : 0 < Real.sqrt 402 * L / d)
    (le_max_left _ _)
  refine ⟨R,pR,?_⟩
  intro ξ h
  change 1/L ≤ heatMoment ξ 1 ∧ heatMoment ξ D₀ ≤ L at h
  constructor
  · rw [heat_focus ξ k zero_lt_one,mul_one]
    have cmp := heat_bound (s := 1) zero_lt_one (by norm_num : (1:ℝ) ≤ 402) ξ
    rw [Real.sqrt_one,div_one] at cmp
    have low := (div_le_iff₀' ps).mpr (h.1.trans cmp)
    calc
      1/R ≤ 1/(Real.sqrt 402 * L / d) :=
        one_div_le_one_div_of_le (by positivity) (le_max_left _ _)
      _ = d * ((1/L) / Real.sqrt 402) := by field_simp <;> ring
      _ ≤ d * heatMoment ξ 402 := mul_le_mul_of_nonneg_left low pd.le
  · rw [heat_focus ξ k (by norm_num : (0:ℝ) < 128)]
    have cmp := heat_bound (by norm_num : (0:ℝ)<402*128)
      (by norm_num [D₀] : (402:ℝ)*128 ≤ D₀) ξ
    exact (mul_le_mul_of_nonneg_left
      (cmp.trans (mul_le_mul_of_nonneg_left h.2 pc.le)) pd.le).trans (le_max_right _ _)

universe z w

def unitDefect {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Paths.Process Ω) (μ ν : FiniteMeasure ℝ) (k ρ : ℝ)
    (Φ : FiniteMeasure ℝ → ℝ) : ℝ :=
  let M (A : Paths.Process Ω) (w : Ω) :=
    (1-401/402:ℝ)^(-ρ) * atZoom Φ A k (1-401/402) 1 0 w
  Real.sqrt (Φ μ * Φ ν) - ∫ w, Real.sqrt (M X w * M Y w) ∂P

def unitOccupation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (u v : Paths.Field Ω) (γ : ℝ) (n : ℕ) : ℝ :=
  ∫ w, (∫ t in Icc (0:ℝ) (401/402), ∫ y in Icc (-(n:ℝ)) (n:ℝ),
    min 1 (|(u t.toNNReal w y : ℝ) - v t.toNNReal w y|^γ)) ∂P

/-- A single actual same-driver pair, at deterministic unit-time starts.
    Its defect and occupation must be read from this very pair. -/
def UnitLaw (j : Driver) (γ ρ : ℝ) (Φ : FiniteMeasure ℝ → ℝ)
    (μ ν : FiniteMeasure ℝ) (n : ℕ) (p : ℝ × ℝ) : Prop :=
  ∃ (S : Type z) (mS : MeasurableSpace S) (Q : Measure S) (_iQ : IsProbabilityMeasure Q)
    (G : Filtration ℝ≥0 mS) (_rc : G.IsRightContinuous) (_cp : G.IsComplete Q)
    (X Y : Paths.Process S) (u v : Paths.Field S),
    Coupled j Q G γ μ ν X Y u v ∧
    p.1 = unitDefect Q X Y μ ν (SHEClosed.Joint.scaling j.order γ) ρ Φ ∧
    p.2 = unitOccupation Q u v γ n

def CompactLaw (j : Driver) (γ ρ : ℝ) (Φ : FiniteMeasure ℝ → ℝ)
    (R : ℝ) (n : ℕ) (p : ℝ × ℝ) : Prop :=
  ∃ μ ν, spectralBox R μ ∧ spectralBox R ν ∧ UnitLaw.{z} j γ ρ Φ μ ν n p

/-- Only r₁=401/402 and integer compact intervals from the deterministic
    common-noise rigidity assertion are consumed. -/
def RigiditySequence (j : Driver) (γ ρ : ℝ) (Φ : FiniteMeasure ℝ → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ n : ℕ, ∀ p : ℕ → ℝ × ℝ,
    (∀ i, CompactLaw.{z} j γ ρ Φ R n (p i)) →
    Tendsto (fun i => (p i).1) atTop (𝓝 0) → Tendsto (fun i => (p i).2) atTop (𝓝 0)

/-- Remaining disintegration and time-space scaling interface. The
    unit starts are fixed by the observed physical states. No selection
    of the pair measurable in the conditioning variable is required. -/
def PairRestart.{r,s} (j : Driver) (γ b ρ : ℝ) (Φ : FiniteMeasure ℝ → ℝ) : Prop :=
  ∀ L : ℝ, 0 < L → ∀ n : ℕ, ∃ (m : ℕ) (C : ℝ), 0 < C ∧
    EveryWindow.{s} j γ b ρ Φ (fun r => r.inside L →
      let k := SHEClosed.Joint.scaling j.order γ
      ∃ p : ℝ × ℝ, UnitLaw.{r} j γ ρ Φ (focus 402 k 0 r.left) (focus 402 k 0 r.right) m p ∧
        p.1 = r.loss ∧ r.moment n ≤ C * p.2)

theorem epsilon_delta {C : ℝ × ℝ → Prop}
    (seq : ∀ p : ℕ → ℝ × ℝ, (∀ i, C (p i)) →
      Tendsto (fun i => (p i).1) atTop (𝓝 0) → Tendsto (fun i => (p i).2) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p, C p → 0 ≤ p.1 → p.1 ≤ δ → p.2 ≤ η := by
  by_contra! h
  have bad (n : ℕ) := h (1/((n:ℝ)+1)) (by positivity)
  choose p cp np ds large using bad
  have ht : Tendsto (fun i => (p i).1) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat np ds
  obtain ⟨n,hn⟩ := ((seq p cp ht).eventually (gt_mem_nhds hη)).exists
  exact (not_lt_of_ge hn.le) (large n)

theorem restart_rigidity {j : Driver} {γ b ρ : ℝ} {Φ : FiniteMeasure ℝ → ℝ}
    (sign : EveryWindow.{w} j γ b ρ Φ (fun r => 0 ≤ r.loss))
    (seq : RigiditySequence.{z} j γ ρ Φ)
    (restart : PairRestart.{z,w} j γ b ρ Φ) : UniformRigid.{w} j γ b ρ Φ := by
  intro L hL n η hη
  let k := SHEClosed.Joint.scaling j.order γ
  obtain ⟨R,pR,compact⟩ := box_to_spectral hL k
  obtain ⟨m,C,pC,lift⟩ := restart L hL n
  obtain ⟨δ,pδ,small⟩ := epsilon_delta (seq R pR m) (div_pos hη pC)
  refine ⟨δ,pδ,?_⟩
  intro S mS Q iQ G rc cp μ ν X Y u v c h hh hu l hl x
  filter_upwards [sign c h hh hu l hl x,lift c h hh hu l hl x] with w pos realize
  let r := readAt Q G Φ X Y u v j.order γ b k ρ h l x w
  change r.inside L → r.loss ≤ δ → r.moment n ≤ η
  intro hit le
  obtain ⟨p,law,eq,moment⟩ := realize hit
  have law' : CompactLaw.{z} j γ ρ Φ R m p :=
    ⟨_,_,compact _ hit.1,compact _ hit.2,law⟩
  have small' := small p law' ((show 0 ≤ r.loss from pos).trans_eq eq.symm)
    (eq.trans_le le)
  exact moment.trans ((le_div_iff₀' pC).mp small')

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.spectralBox
#print axioms CriticalGeometry.DF5.spectralBox
#check @CriticalGeometry.DF5.heat_bound
#print axioms CriticalGeometry.DF5.heat_bound
#check @CriticalGeometry.DF5.heat_focus
#print axioms CriticalGeometry.DF5.heat_focus
#check @CriticalGeometry.DF5.box_to_spectral
#print axioms CriticalGeometry.DF5.box_to_spectral
#check @CriticalGeometry.DF5.unitDefect
#print axioms CriticalGeometry.DF5.unitDefect
#check @CriticalGeometry.DF5.unitOccupation
#print axioms CriticalGeometry.DF5.unitOccupation
#check @CriticalGeometry.DF5.UnitLaw
#print axioms CriticalGeometry.DF5.UnitLaw
#check @CriticalGeometry.DF5.CompactLaw
#print axioms CriticalGeometry.DF5.CompactLaw
#check @CriticalGeometry.DF5.RigiditySequence
#print axioms CriticalGeometry.DF5.RigiditySequence
#check @CriticalGeometry.DF5.PairRestart
#print axioms CriticalGeometry.DF5.PairRestart
#check @CriticalGeometry.DF5.epsilon_delta
#print axioms CriticalGeometry.DF5.epsilon_delta
#check @CriticalGeometry.DF5.restart_rigidity
#print axioms CriticalGeometry.DF5.restart_rigidity
