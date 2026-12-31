import Unified.Laplace30.ActualWeak
open MeasureTheory Filter Set SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Unified.Laplace30
universe u
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} {T : ℝ≥0} {K : Terminal} {Y : DualOrder.GridFamily Ω}
    {U : State → Paths.Process Ω} {d : ClockRoot.Driver P F α} {B : Strong.Fixed α}

namespace Mesh
open Unified.Laplace30.Lattice
variable {L δ M : ℝ}

omit [IsProbabilityMeasure P] in
theorem forward_realized (k : ℕ) (x g : Profile) (hm : Measurable (Y k x T)) :
    forward (sites k) (width k) g (realized P Y T k) x =
    DualOrder.Lattice.forward P (DualOrder.domain k) (DualOrder.mesh k) T (Y k) g x := by
  unfold forward realized DualOrder.Lattice.forward
  rw [sites_match,width_match,integral_map hm.aemeasurable
    (show Continuous (fun z : Profile => Real.exp (-DualOrder.mesh k *
      ∑ i ∈ DualOrder.domain k, z i * g i)) by fun_prop).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with ω
  simp only [Theory13.laplace,neg_mul]

theorem separated_realized (ok : RootAux.Admissible α γ) (ht : 0 < T)
    (p : DualOrder.GridPass P U T Y)
    (mY : ∀ k, ∀ x ∈ DualOrder.Lattice.cone (DualOrder.domain k), Measurable (Y k x T))
    (hc : DualOrder.GridComparison P B ok.lower ok.upper ok.power ok.sub T Y)
    (hd : 0 ≤ δ) :
    SeparatedProduct (realized P Y T) L M δ := by
  intro f hf _ _ μ ν _ _
  refine (Eventually.of_forall ?_).frequently
  intro k _
  let g : SHEUnified.R3.Start (DualOrder.domain k) :=
    ⟨(test k hf).val,fun i hi => (test k hf).property i ((sites_match k).symm ▸ hi)⟩
  have h := DualOrder.Lattice.lattice_dual_proof (DualOrder.mesh_pos k) B.pos ok.lower
    ok.upper ok.power ok.sub ht (DualOrder.activity B.A k) (DualOrder.activity_binary B.A k)
    g (Y k) (p.positive k) (hc k g)
  have nn : 0 ≤ priced (realized P Y T) hf k (starts k μ) :=
    integral_nonneg (fun _ => (Real.exp_pos _).le)
  refine (mul_le_mul_of_nonneg_left (sub_le_self _ hd) nn).trans ?_
  have hm := (cone_match k _).mp (starts_mem k μ)
  have hn := (cone_match k _).mp (starts_mem k ν)
  have hp : starts k μ + starts k ν ∈ DualOrder.Lattice.cone (DualOrder.domain k) :=
    fun i hi => add_nonneg (hm i hi) (hn i hi)
  unfold priced
  rw [forward_realized k _ _ (mY _ _ hm),forward_realized k _ _ (mY _ _ hn),
    forward_realized k _ _ (mY _ _ hp)]
  exact h.2 _ hm _ hn

end Mesh

end Unified.Laplace30
