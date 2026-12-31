import Unified.DotTakeover.ContinuumDC.Limit
import Unified.DotTakeover.ContinuumDC.Physical
import Unified.Laplace30.Pass34Laplace

/-!
V8 continuum-decreasing-correlation-proof on the original physical drivers.
The selected joint grid, its finite estimates and the weak limit all
come from the proven lattice_pass_proof on these very inputs.

Statement SHA256 a06a8034e9410f43fd2c3d5455d15fbc80dc0a5529b7bba4bbce10023317aff7
Proof SHA256 1dcef5a96b06f68ff0ee12efc6b4f029e58ca48e82ce68f385b2004186d12fd7
lattice-pass SHA256 6986f833eccea2352eae3ddd7ca8d1eac11e051ad9ba7117ba45fb39bae87cf3
-/
noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
namespace Unified.Theory12.ContinuumDC

open Local16 (SchemePath)
open Local16.Strong (Fixed)
open Local16.ClockRoot (Driver)

universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a γ : ℝ} {d : Driver P F a} {b : Fixed a}
    {μ ν : State} {X Y : Paths.Process Ω} {u w : Paths.Field Ω}
    {v : ℝ≥0}


open Unified.Laplace30.DualOrder (lattice_pass_proof start)
open Unified.Laplace30.DualOrder.Pass (Common Ordinary Solves FiniteSystem path)
open Theory12.DC30 (JumpFamily)
attribute [local instance] Theory15.stateBorel Local16.Strong.Stamp.state_polish

def starts (μ ν : State) : Bool → State := fun i => if i then μ+ν else μ

def levels (B : JumpFamily Bool Ω) (i : Bool) (v : ℝ≥0) : Layers Ω :=
  fun k ω => B i k ω v

/-- Consequences on a particular simultaneous mesh. The actual common
equations are included separately in the conclusion of actual_pair. -/
structure MeshFacts (P : Measure Ω) (ν : State) (v : ℝ≥0)
    (X Y : Ω → State) (x y : Layers Ω) : Prop where
  mx : ∀ k, Measurable (x k)
  my : ∀ k, Measurable (y k)
  hy : ∀ k, ∀ᵐ ω ∂P, ∀ i, 0 ≤ y k ω i
  ho : ∀ k, ∀ᵐ ω ∂P, y k ω ≤ x k ω
  finite : ∀ k, FiniteComparison P v (mass (k+2) ν) (x k) (y k)
  joint : JointLimit P x y X Y

variable {B : JumpFamily Bool Ω}

theorem observe_joint {V : Bool → Paths.Process Ω}
    (hm : ∀ i k, Measurable (levels B i v k))
    (hl : Laplace30.DualOrder.Pass.JointLimit P B v V) :
    JointLimit P (levels B true v) (levels B false v) (V true v) (V false v) := by
  let : MetricSpace (Bool → State) := TopologicalSpace.metrizableSpaceMetric (Bool → State)
  have hu : TendstoInMeasure P (Laplace30.DualOrder.Pass.measures B v) atTop
      (fun ω i => V i v ω) := hl
  intro θ hθ
  have hn (k : ℕ) : AEStronglyMeasurable (fun ω => θ
      (layer (levels B true v) k ω, layer (levels B false v) k ω)) P := by
    have hc := cellMeasure_continuous (Nat.succ_pos (k+1))
    exact (hθ.comp ((hc.comp continuous_fst).prodMk
      (hc.comp continuous_snd))).comp_stronglyMeasurable
        ((hm true k).prodMk (hm false k)).stronglyMeasurable |>.aestronglyMeasurable
  intro ε hε
  apply tendsto_of_subseq_tendsto
  intro s hs
  obtain ⟨r,_,he⟩ := (hu.comp hs).exists_seq_tendsto_ae
  refine ⟨r,?_⟩
  exact tendstoInMeasure_of_tendsto_ae
    (g:=fun ω => θ (V true v ω,V false v ω)) (fun n => hn (s (r n)))
    (he.mono fun _ hw => (hθ.tendsto _).comp
      ((tendsto_pi_nhds.mp hw true).prodMk_nhds (tendsto_pi_nhds.mp hw false))) ε hε

omit [F.IsComplete P] in
/-- The finite theorem takes cell masses. In its two solution clauses
the actual starting densities are those masses divided by the mesh. -/
theorem finite_levels {ha : Local16.RootAux.Admissible a γ}
    (fs : FiniteSystem.{u,0} d b ha) (h : Common d b ha (starts μ ν) B)
    (k : ℕ) (ho : ∀ᵐ ω ∂P, levels B false v k ω ≤ levels B true v k ω) :
    FiniteComparison P v (mass (k+2) ν) (levels B true v k) (levels B false v k) := by
  have q : Solves (seed (k+2) (μ+ν : State)) (B true k) d b ha := h true k
  rw [funext (seed_add_mass (k+2) μ ν)] at q
  apply of_finite_expectation ho
  rintro f hf _ φ mφ pφ ⟨C,hC⟩ dφ
  exact fs.finite_sign (k:=k) (X:=B true k) (Z:=B false k)
    (mass (k+2) μ) (mass (k+2) ν) (mass_nonneg _ _) (mass_nonneg _ _) q (h false k)
    v f hf φ mφ dφ pφ ⟨C,fun t => (le_abs_self (φ t)).trans (hC t)⟩

/-- The time read of the selected simultaneous solutions is measurable.
Both the white and the marked evolutions start from the actual cell density. -/
theorem measurable_grids (d : Driver P F a) (b : Fixed a)
    (ha : Local16.RootAux.Admissible a γ) (M : Bool → State) (hv : 0 < v) :
    ∃ B : JumpFamily Bool Ω, Common d b ha M B ∧ ∀ i k, Measurable (levels B i v k) := by
  obtain ⟨_,G,_,g,_,hall⟩ := lattice_pass_proof.{u,0} d b ha
  refine ⟨fun i k => path G k (start k (M i)),(hall M).1,?_⟩
  intro i k
  have e := g.evolution hv
  have hm : Measurable (fun ω => Laplace30.DualOrder.vector k (G k (start k (M i)) v ω)) :=
    measurable_pi_iff.mpr fun j => (measurable_pi_apply j.val).comp
      (((e k).law _ (Laplace30.DualOrder.start_nonneg k (M i))).obs v
        ⟨v.coe_nonneg,le_rfl⟩)
  exact hm

theorem grid_facts {ha : Local16.RootAux.Admissible a γ}
    (common : Common d b ha (starts μ ν) B) (hm : ∀ i k, Measurable (levels B i v k))
    {V : Bool → Paths.Process Ω} (q : Ordinary d b γ (starts μ ν) V) (hv : 0 < v) :
    MeshFacts P ν v (V true v) (V false v) (levels B true v) (levels B false v) := by
  obtain ⟨fs,_,_,_,_,hall⟩ := lattice_pass_proof.{u,0} d b ha
  obtain ⟨ord,lim⟩ := (hall (starts μ ν)).2.2 B common
  have ho (k : ℕ) : ∀ᵐ ω ∂P, levels B false v k ω ≤ levels B true v k ω :=
    ord.mono fun _ hw => (hw false k v).2 true (seed_mono_mass (k+2) μ ν)
  refine ⟨hm true,hm false,?_,ho,?_,observe_joint hm (lim V q v hv)⟩
  · intro k
    exact ord.mono fun _ hw => (hw false k v).1
  · exact fun k => finite_levels (μ:=μ) (ν:=ν) fs common k (ho k)

theorem actual_pair
    (hx : SchemePath d b.scheme γ (μ+ν) X u)
    (hy : SchemePath d b.scheme γ μ Y w) (hv : 0 < v) :
    ∃ B : JumpFamily Bool Ω, Common d b (admissible hx) (starts μ ν) B ∧
      MeshFacts P ν v (X v) (Y v) (levels B true v) (levels B false v) := by
  obtain ⟨B,common,hm⟩ := measurable_grids d b (admissible hx) (starts μ ν) hv
  let V : Bool → Paths.Process Ω := fun i => if i then X else Y
  have q : Ordinary d b γ (starts μ ν) V := by
    intro i
    cases i
    · exact ⟨w,hy⟩
    · exact ⟨u,hx⟩
  exact ⟨B,common,grid_facts common hm q hv⟩

/-- The unbounded random product is integrable as part of the conclusion. -/
theorem continuum_pair
    (hx : SchemePath d b.scheme γ (μ+ν) X u)
    (hy : SchemePath d b.scheme γ μ Y w) (hv : 0 < v)
    (g : ℝ →ᵇ ℝ) (hg : ∀ z, 0 ≤ g z) (ψ : State →ᵇ ℝ)
    (hψ : ∀ η, 0 ≤ ψ η) (hd : decrease ψ) :
    Integrable (fun ω => ψ (Y v ω)) P ∧
    Integrable (fun ω => increment g (X v ω) (Y v ω) * ψ (Y v ω)) P ∧
    (∫ ω, increment g (X v ω) (Y v ω) * ψ (Y v ω) ∂P) ≤
      (∫ z, ∫ y, heatKernel v (y-z) * g y ∂volume ∂ν.toMeasure) *
        ∫ ω, ψ (Y v ω) ∂P := by
  obtain ⟨B,_,h⟩ := actual_pair hx hy hv
  exact continuum_limit ν (NNReal.coe_pos.mpr hv)
    h.mx h.my h.hy h.ho h.finite h.joint g hg ψ hψ hd

theorem gap_integral {η ρ : State} (hle : ρ.toMeasure ≤ η.toMeasure) (g : ℝ →ᵇ ℝ) :
    (∫ z, g z ∂(η.toMeasure - ρ.toMeasure)) = increment g η ρ := by
  unfold increment
  have eq := integral_add_measure (g.integrable (η.toMeasure - ρ.toMeasure))
    (g.integrable ρ.toMeasure)
  rw [Measure.sub_add_cancel_of_le hle] at eq
  exact eq_sub_iff_add_eq.mpr eq.symm

/-- The V8 statement, on the original law of W or N. The ordered
difference here is actual subtraction of the two finite measures. -/
theorem continuum_decreasing_correlation
    (hx : SchemePath d b.scheme γ (μ+ν) X u)
    (hy : SchemePath d b.scheme γ μ Y w) (hv : 0 < v)
    (g : ℝ →ᵇ ℝ) (hg : ∀ z, 0 ≤ g z) (ψ : State →ᵇ ℝ)
    (hψ : ∀ η, 0 ≤ ψ η) (hd : decrease ψ) :
    (∫ ω, (∫ z, g z ∂((X v ω).toMeasure - (Y v ω).toMeasure)) * ψ (Y v ω) ∂P) ≤
      (∫ z, ∫ y, heatKernel v (y-z) * g y ∂volume ∂ν.toMeasure) *
        ∫ ω, ψ (Y v ω) ∂P := by
  refine le_trans (le_of_eq (integral_congr_ae ?_))
    (continuum_pair hx hy hv g hg ψ hψ hd).2.2
  filter_upwards [order_pair hx hy] with ω hw
  rw [gap_integral (hw v) g]

end Unified.Theory12.ContinuumDC
