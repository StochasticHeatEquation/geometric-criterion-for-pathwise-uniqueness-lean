import Unified.Laplace30.PriorObserve
open MeasureTheory Filter Set SheTheorem
open Unified.Theory12 Unified.Theory12.DC30
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30.MarkedGrid
universe u
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {T : ℝ≥0} {K : Terminal} {Y : DualOrder.GridFamily Ω}
    {U : State → Paths.Process Ω} {d : ClockRoot.Driver P F α} {B : Strong.Fixed α}
    {g : ℝ →ᵇ ℝ} {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    {b : Strong.Fixed a.val} {μ : State} {Z : Paths.Process Ω} {v : Paths.Field Ω}
local instance : BorelSpace State := Theory15.stateBorel

variable {R : ℝ≥0}

omit [IsProbabilityMeasure P] in
theorem grid_mono (e : DualOrder.GridEvolution P B γ R Y) (ht : T ≤ R) :
    DualOrder.GridEvolution P B γ T Y := by
  have ht' : (T:ℝ) ≤ R := NNReal.coe_le_coe.mpr ht
  have sub : Icc (0:ℝ) T ⊆ Icc 0 (R:ℝ) := Icc_subset_Icc le_rfl ht'
  intro k
  refine ⟨?_,(e k).initial,?_,?_⟩
  · intro x hx
    have h := (e k).law x hx
    exact ⟨fun t h' => h.obs t (sub h'),fun t h' => h.positive t (sub h'),
      fun t h' => (h.fixed t (sub h')).mono fun _ hh => hh.mono sub⟩
  · intro x hx
    have h := (e k).moment x hx
    exact ⟨h.joint,fun t h' => h.fixed t (sub h'),h.total.mono_measure
      (Measure.restrict_mono (Ioc_subset_Ioc le_rfl ht') le_rfl)⟩
  · exact fun x hx w hw s t hs he hu =>
      (e k).dynkin x hx w hw s t hs he (hu.trans ht')

theorem dual_mono {ok : RootAux.Admissible α γ}
    (d : DualOrder.DualSystems B ok R) (ht : T ≤ R) :
    DualOrder.DualSystems B ok T := by
  intro k f n V W h u hu s t hs he hh
  exact d k f n V W h u hu s t hs he (hh.trans (NNReal.coe_le_coe.mpr ht))

def gridAverage (P : Measure Ω) (Y : DualOrder.GridFamily Ω)
    (g : ℝ →ᵇ ℝ) (s : ℝ) (n : ℕ) (μ : State) :=
  ∫ ω, payoff g (readAt Y μ n s ω) ∂P

omit [IsProbabilityMeasure P] in
theorem average_eq (e : DualOrder.GridEvolution P B γ T Y)
    (hg : ∀ x, 0 ≤ g x) (n : ℕ) (μ : State) :
    gridAverage P Y g T n μ =
      DualOrder.Lattice.forward P (DualOrder.domain n) (DualOrder.mesh n) T (Y n)
        (DualOrder.cellTest n g hg).val (DualOrder.start n μ) := by
  apply integral_congr_ae
  filter_upwards [((e n).law _ (DualOrder.start_nonneg n μ)).positive T
    ⟨T.coe_nonneg,le_rfl⟩] with ω hw
  exact (DualOrder.read_cell n g hg _ hw).symm

theorem finite_product (ok : RootAux.Admissible α γ) (e : DualOrder.GridEvolution P B γ R Y)
    (dual : DualOrder.DualSystems B ok R) (hg : ∀ x, 0 ≤ g x) {s : ℝ} (hs : s ∈ Ioc 0 (R:ℝ))
    (n : ℕ) (μ ν : State) :
    gridAverage P Y g s n μ * gridAverage P Y g s n ν ≤ gridAverage P Y g s n (μ+ν) := by
  let t : ℝ≥0 := ⟨s,hs.1.le⟩
  have hp : 0 < t := NNReal.coe_pos.mp hs.1
  have ht : t ≤ R := NNReal.coe_le_coe.mp hs.2
  have eq := average_eq (grid_mono e ht) hg n
  have hc := (grid_mono e ht).compare ok hp (dual_mono dual ht)
  have h := DualOrder.Lattice.lattice_dual_proof (DualOrder.mesh_pos n) B.pos ok.lower
    ok.upper ok.power ok.sub hp (DualOrder.activity B.A n) (DualOrder.activity_binary B.A n)
    (DualOrder.cellTest n g hg) (Y n) (fun x hx => ((grid_mono e ht n).law x hx).positive)
    (hc n (DualOrder.cellTest n g hg))
  change gridAverage P Y g t n μ * gridAverage P Y g t n ν ≤ gridAverage P Y g t n (μ+ν)
  rw [eq,eq,eq,show DualOrder.start n (μ+ν) = DualOrder.start n μ + DualOrder.start n ν from
    DualOrder.cells_add _ _ _ _]
  exact h.2 _ (DualOrder.start_nonneg n μ) _ (DualOrder.start_nonneg n ν)

end Unified.Laplace30.MarkedGrid
