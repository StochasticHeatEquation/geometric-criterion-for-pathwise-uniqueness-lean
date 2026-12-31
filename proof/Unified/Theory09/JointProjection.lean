import Unified.Theory09.VectorTaylor

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09
open ProbabilityTheory

variable {ι : Type*} [Fintype ι] {φ : (ι → ℝ) → ℝ} {B : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
    {θ : Ω → ℝ≥0} {T : ℝ≥0} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {γ : ℝ} {f g : ℝ → ℝ}
variable {b : ι → ℝ → ℝ}
open Laplace

def markVector (γ : ℝ) (u : Paths.Field Ω) (b : ι → ℝ → ℝ) (z : Ω × Point) (i : ι) :=
  markField γ u (b i) z.1 z.2

def pastVector (X : Paths.Process Ω) (b : ι → ℝ → ℝ) (ω : Ω) (p : Point) (i : ι) :=
  beforeMark X (b i) ω p

def currentVector (X : Paths.Process Ω) (b : ι → ℝ → ℝ) (ω : Ω) (p : Point) (i : ι) :=
  atMark X (b i) ω p

def pastBand (D : MarkedPRM a P F) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω)
    (θ : Ω → ℝ≥0) (γ : ℝ) (u : Paths.Field Ω) (b : ι → ℝ → ℝ) (n : ℕ)
    (ω : Ω) (p : Point) (i : ι) := bandRead D μ X θ γ u (b i) n ω p.1

def markBand (a : Index) (θ : Ω → ℝ≥0) (γ : ℝ) (u : Paths.Field Ω)
    (b : ι → ℝ → ℝ) (n : ℕ) (z : Ω × Point) (i : ι) := bandTest a θ γ u (b i) n z

variable [F.IsComplete P] [F.IsRightContinuous]

theorem joint_atoms (S : LocalSolution D γ μ X u) (hb : ∀ i, Gaussian.IsTest (b i)) :
    ∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 →
      currentVector X b ω p = pastVector X b ω p + markVector γ u b (ω,p) := by
  filter_upwards [ae_all_iff.mpr fun i => projection_atoms S (hb i)] with ω hw p hp
  exact funext fun i => hw i p hp

theorem joint_band_ucp (S : LocalSolution D γ μ X u)
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0))) (ht : ∀ ω, θ ω ≤ T)
    (hb : ∀ i, Gaussian.IsTest (b i)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ p : Point,
      0 < p.1 → p.1 ≤ θ ω →
      ‖pastBand D μ X θ γ u b (j n) ω p - pastVector X b ω p‖ ≤ (1/2:ℝ)^n := by
  let E := fun (k n : ℕ) (i : ι) => {ω | ∃ t ≤ T,
    (1/2:ℝ)^k < |bandProjection D μ X θ γ u (b i) n t ω -
      Gaussian.pair (X (min (θ ω) t) ω) (b i)|}
  have he (k : ℕ) : Tendsto (fun n => P (⋃ i, E k n i)) atTop (𝓝 0) := by
    have hi (i : ι) : Tendsto (fun n => P (E k n i)) atTop (𝓝 0) :=
      projection_ucp S hθ (hb i) T _ (by positivity)
    have hs : Tendsto (fun n => ∑ i, P (E k n i)) atTop (𝓝 (∑ _ : ι, (0:ℝ≥0∞))) :=
      tendsto_finsetSum _ fun i _ => hi i
    simp only [Finset.sum_const_zero] at hs
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun _ => zero_le) (fun n => measure_iUnion_fintype_le P (E k n))
  obtain ⟨j,hj,hu⟩ := outer_diagonal (B := fun k n => ⋃ i, E k n i) he
  refine ⟨j,hj,?_⟩
  filter_upwards [hu,S.paths.cadlag,ae_all_iff.mpr fun i =>
    ae_all_iff.mpr fun n => bandRead_left S hθ (hb i) n] with ω hw hx hm
  filter_upwards [hw] with n hn p hp hle
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have : (𝓝[<] p.1).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hp⟩
  have hl := ((pair_cont (hb i)).tendsto _).comp (hx.tendsto_nhdsLT_leftLim p.1)
  rw [Real.norm_eq_abs]
  apply le_of_tendsto (((hm i (j n) p.1).sub hl).abs)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' := (show s < p.1 from hs).le.trans hle
  apply le_of_not_gt
  intro h
  apply hn
  exact mem_iUnion.mpr ⟨i,s,hs'.trans (ht ω),by rw [min_eq_right hs']; exact h⟩

end Unified.Theory09
