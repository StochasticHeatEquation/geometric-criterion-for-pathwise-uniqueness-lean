import JointTransport.Limit

/- Glue the actual weighted vague charts already used by Theory06.
Uniqueness on the dense finite states gives one value for every bounded
level. Compatibility and positivity on infinite states are proved here. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped ENNReal NNReal Topology
namespace Unified.JointTransport.Rigidity
open Local17 Local17.Physical
open Theory06.Vague (density positiveL1loc localL1 realVague valueY withinY)

universe v
attribute [local instance] Pair.m Pair.pr Pair.rc Pair.ic
variable {i : Option Stable.Index} {γ L k ρ t s : ℝ} {Φ : FM → ℝ} {G : Measure ℝ → ℝ}

open Theory06.Vague (Chart embed code hull truncation compatible code_vague)
open scoped Classical

def chartData (Φ : FM → ℝ) : Prop :=
  ∀ L : ℝ, ∃ g : Chart L → ℝ, Theory06.Vague.Extends embed Φ L g

def chartValue (a : chartData Φ) (μ : Measure ℝ) :=
  if h : code μ ∈ hull (valueY μ) then
    (a (valueY μ)).choose ⟨code μ,h⟩
  else 0

theorem chartValue_eq (a : chartData Φ) {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    (b : withinY μ L) :
    chartValue a μ = (a L).choose ⟨code μ,truncation b⟩ := by
  have u : code μ ∈ hull (valueY μ) := truncation ⟨b.1,le_rfl⟩
  rw [chartValue,dif_pos u]
  exact compatible b.2 (a (valueY μ)).choose_spec (a L).choose_spec ⟨code μ,u⟩

theorem chartValue_finite (a : chartData Φ) (μ : FM) :
    chartValue a (μ : Measure ℝ) = Φ μ := by
  have h : withinY (μ : Measure ℝ) (Theory06.Vague.Y μ) :=
    ⟨Theory06.Vague.moment_int μ (by norm_num),le_rfl⟩
  rw [chartValue_eq a h]
  exact (a (Theory06.Vague.Y μ)).choose_spec.2 ⟨μ,show Theory06.Vague.Y μ ≤ Theory06.Vague.Y μ from le_rfl⟩

theorem chartValue_limit (a : chartData Φ) {q : ℕ → Measure ℝ} {μ : Measure ℝ}
    (fin : ∀ n, IsLocallyFiniteMeasure (q n)) (fm : IsLocallyFiniteMeasure μ)
    (b : ∀ n, withinY (q n) L) (c : withinY μ L) (lim : realVague q μ) :
    Tendsto (fun n => chartValue a (q n)) atTop (𝓝 (chartValue a μ)) := by
  letI := fm
  letI : ∀ n, IsLocallyFiniteMeasure (q n) := fin
  let f (n : ℕ) : Chart L := ⟨code (q n),truncation (b n)⟩
  let z : Chart L := ⟨code μ,truncation c⟩
  have h : Tendsto f atTop (𝓝 z) :=
    tendsto_subtype_rng.mpr ((code_vague fin).mpr lim)
  rw [chartValue_eq a c]
  exact (((a L).choose_spec.1.tendsto z).comp h).congr'
    (Eventually.of_forall fun n => (chartValue_eq a (b n)).symm)

theorem chartValue_extends {K : Law} (e : Spectral K k ρ Φ) (a : chartData Φ) :
    Extends Φ (chartValue a) := by
  have f0 : Φ 0 = 0 := by
    refine le_antisymm ((e.weight 0).2.trans ?_) (e.weight 0).1
    have h0 : Local17.Physical.moment 0 128 = 0 := Local17.Physical.moment_zero 128
    rw [wide,h0,Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0),zero_mul]
  have g0 : chartValue a 0 = 0 := (chartValue_finite a 0).trans f0
  refine ⟨⟨g0,?_,?_⟩,chartValue_finite a⟩
  · intro y hy
    obtain ⟨b,hb,lo⟩ := e.box y hy
    refine ⟨b,hb,fun ν hν => ?_⟩
    rw [chartValue_finite]
    exact lo ν hν
  · intro q μ l fi fm b c lim
    exact chartValue_limit a fi fm b c lim

/-- Every other levelwise continuous extension agreeing on finite states
gives the same values. The absorption group can use its own realization. -/
theorem extensions_agree (e : Extends Φ G) {H : Measure ℝ → ℝ} (d : Extends Φ H)
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] (b : withinY μ L) : G μ = H μ := by
  obtain ⟨ν,hν,he,q,hq⟩ := Theory06.Vague.code_represents L
    ⟨code μ,truncation b⟩
  let seq := fun n => ((q n).val : Measure ℝ)
  letI := hν
  have hμ : ν = μ := Theory06.Vague.code_inj he
  have lim : realVague seq μ := hμ ▸ hq
  have lev (n : ℕ) : withinY (seq n) L :=
    ⟨Theory06.Vague.moment_int (q n).val (by norm_num),(q n).property⟩
  have eg := e.cont (fun n => inferInstance) inferInstance lev b lim
  have eh := d.cont (fun n => inferInstance) inferInstance lev b lim
  exact tendsto_nhds_unique eg (eh.congr' (Eventually.of_forall fun n =>
    (d.agree (q n).val).trans (e.agree (q n).val).symm))

end Unified.JointTransport.Rigidity

#check @Unified.JointTransport.Rigidity.chartValue_eq
#print axioms Unified.JointTransport.Rigidity.chartValue_eq
#check @Unified.JointTransport.Rigidity.chartValue_finite
#print axioms Unified.JointTransport.Rigidity.chartValue_finite
#check @Unified.JointTransport.Rigidity.chartValue_limit
#print axioms Unified.JointTransport.Rigidity.chartValue_limit
#check @Unified.JointTransport.Rigidity.chartValue_extends
#print axioms Unified.JointTransport.Rigidity.chartValue_extends
#check @Unified.JointTransport.Rigidity.extensions_agree
#print axioms Unified.JointTransport.Rigidity.extensions_agree
