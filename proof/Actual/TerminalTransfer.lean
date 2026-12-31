import Actual.AppendTest
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Slice
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open PathSpace Driven
open scoped CompactlySupported
variable {t : ℝ≥0} {b : Scheme a}
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] [IsProbabilityMeasure P]
attribute [local instance] measure_borel measure_countable
variable {Fn : ∀ n, Filtration ℝ≥0 (mn n)} [∀ n, (Fn n).IsComplete (Pn n)]
    [∀ n, (Fn n).IsRightContinuous] [F.IsComplete P] [F.IsRightContinuous]
    {j : ℕ → ℕ} {H : ℝ≥0 → Test → Ω → ℝ} {X : Paths.Process Ω}

variable (D : ∀ n, MarkedPRM δ (Pn n) (Fn n)) (L : ∀ n, Layer δ (j n))
    (μ : FiniteMeasure ℝ) (b : Scheme a) (hp : ∀ n, 0 < j n)
    (hg : γ ∈ Icc (0:ℝ) 1) (A : Ω → ArrayR)
local notation "Vₙ" => (fun n => stage (D n) (L n) μ b (hp n) hg)
local notation "Mₙ" => (fun n => observation (D n) (L n) μ b (hp n) hg)
local notation "Rₙ" => (fun n => raw (D n) (L n))
local notation "Zₙ" => (fun n => pairAt (D n) (L n) μ b (hp n) hg)

omit [F.IsComplete P] [F.IsRightContinuous] [∀ n, (Fn n).IsRightContinuous] in
theorem terminal_transfer (h : Admissible a γ) (hj : Tendsto j atTop atTop)
    (hx : Paths.WeakData P F a μ X v) (hl : LocalField P v)
    (hr : Recovered P F a μ v H) (hs : Tests P H)
    (law : TendstoInDistribution Zₙ atTop (fun ω => (path v ω,A ω)) Pn P)
    (more : ∀ (Y : ∀ n, Ωn n → ArrayR) (U : Ω → ArrayR),
      TendstoInDistribution (fun n ω => ((path (Vₙ n) ω,Y n ω),Rₙ n ω)) atTop
        (fun ω => ((path v ω,U ω),A ω)) Pn P →
      ApproxLaw Pn P (fun n ω => (path (Vₙ n) ω,Y n ω)) (fun ω => (path v ω,U ω))
        Rₙ A (fun n => pre (D n) (L n) b γ (Vₙ n)) H)
    (ht : 0 < t) :
    TendstoInDistribution (fun n ω => (Zₙ n ω,Mₙ n t ω)) atTop
      (fun ω => ((path v ω,A ω),X t ω)) Pn P := by
  refine append_tests law (fun n => (observation_meas (D n) (L n) μ b (hp n) hg h ht).aemeasurable)
    ((hx.adapted t).mono (F.le _) le_rfl).aemeasurable ?_
  intro i hi
  let first := fun (M : FiniteMeasure ℝ) (j : ℕ) => if j < i then readings M j else 0
  have ha := more (fun n ω => first (Mₙ n t ω)) (fun ω => first (X t ω))
    (hi.continuous_comp exchange_cont)
  obtain ⟨N,hN⟩ := exists_nat_gt t
  have hpos : 0 < N := by exact_mod_cast ht.trans hN
  have htest := ha N hpos _ (good_cut t (probe i)) (within_cut _ hN)
  have hconv := (with_constant htest (heat_initial μ (probe i) j hj)).continuous_comp
    (insert_cont t i)
  refine hconv.congr (fun n => ?_) ?_
  · filter_upwards [finite_test (D n) (L n) μ b (hp n) hg ht i] with ω hw
    exact Prod.ext rfl hw.symm
  filter_upwards [recovered_test hr hx (limit_rep hx.predictable hl) t i,
    block_value hs (probe i) hN.le] with ω hw hb
  rw [← hb] at hw
  exact Prod.ext rfl hw.symm

end SHEClosed.Actual.Slice
