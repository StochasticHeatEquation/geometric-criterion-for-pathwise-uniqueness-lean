import Unified13
open MeasureTheory Set Filter ProbabilityTheory Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal Topology
noncomputable section
namespace Gen.Par.Physical
variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {a j γ α : ℝ} {T : ℝ≥0} {D : PathData Ω} {μ : Measure Ω} {ν : FiniteMeasure ℝ}
set_option maxHeartbeats 480000
set_option maxRecDepth 6000

variable [IsProbabilityMeasure μ] [F.IsRightContinuous] [F.IsComplete μ]
    (P : Gen.Par) (ha : 0 < a) {A : Suite} {R b : ℝ}

def TSlice (μ : Measure Ω) (D : PathData Ω) (a : ℝ) (ha : 0 < a)
    (A : Suite) (u : Unified.Paths.Field Ω) (R b : ℝ) (i : ℕ) :=
  ∀ᵐ y ∂(space R).prod (cut a b), Mean μ D i
    (rawTest P D ha A y.1 y.2)
    (fun t o => generator P D ha A (field u) ((t,o),y))

theorem tslice (path : Unified.Paths.PathData μ F α ν X u)
    (law : ∀ᵐ o ∂μ, Matches D X o ∧ Realized D X u a j T o)
    (hj : 0 ≤ j) (hab : a ≤ b) (i : ℕ)
    (V : ℝ → ℝ → FiniteMeasure ℝ → ℝ) (G : ℝ → ℝ → Ω × ℝ → ℝ)
    (val : ∀ x h, a ≤ h → ∀ m : FiniteMeasure ℝ,
      let z := P.stateAt m (posH a h) x (posH_pos ha h)
      V x h m = P.test A z.z z.n)
    (mean : ∀ x h, a ≤ h → Mean μ D i
      (fun t o => V x h (X t.toNNReal o)) (fun s o => G x h (o,s)))
    (eq : ∀ x h, a ≤ h → ∀ᵐ z ∂stopped μ (shapeStop X u a j (i+1) T T),
      G x h z = P.Ls A (field u z.swap) x h) :
    TSlice P μ D a ha A u R b i := by
  obtain ⟨δ,U,hδ,hbd⟩ := pre_bounds P ha hab R law i
  have m : ∀ᵐ y ∂(space R).prod (cut a b), y.1 ∈ Ioc (-R) R :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have n : ∀ᵐ y ∂(space R).prod (cut a b), y.2 ∈ Ioc a b :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [m,n] with y hx hh
  refine transport P path law ha hj i y.1 y.2 (V y.1 y.2) (G y.1 y.2)
    (mean _ _ hh.1.le) (val _ _ hh.1.le) ?_ ?_
  · rw [posH_eq b ha (show y.2 ∈ Icc a b from ⟨hh.1.le,hh.2⟩)]
    exact eq _ _ hh.1.le
  filter_upwards [hbd] with z hz
  intro act
  exact hδ.trans_le (((hz act).2 y.2 ⟨hh.1.le,hh.2⟩ y.1
    (abs_le.mpr ⟨hx.1.le,hx.2⟩)).1)
