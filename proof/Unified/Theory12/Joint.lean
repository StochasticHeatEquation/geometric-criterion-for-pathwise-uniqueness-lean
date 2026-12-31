import Unified.Theory12.Terminal
import Unified.Theory12.Weak

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem finite_joint {ι : Type*} [Fintype ι] {X : ℕ → Ω → ι → ℝ} {Y : Ω → ι → ℝ}
    (h : ∀ i, TendstoInMeasure P (fun n ω => X n ω i) atTop (fun ω => Y ω i)) :
    TendstoInMeasure P X atTop Y := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  let A (i : ι) (n : ℕ) := {ω | ε ≤ dist (X n ω i) (Y ω i)}
  have hi (i : ι) : Tendsto (fun n => P (A i n)) atTop (𝓝 0) :=
    tendstoInMeasure_iff_dist.mp (h i) ε hε
  have hu : Tendsto (fun n => ∑ i, P (A i n)) atTop (𝓝 (∑ _i : ι, (0 : ℝ≥0∞))) :=
    tendsto_finsetSum _ (fun i _ => hi i)
  rw [Finset.sum_const_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => bot_le) fun n => ?_
  refine (measure_mono ?_).trans (measure_iUnion_fintype_le P (fun i => A i n))
  intro ω hω
  by_contra hn
  exact (not_lt.mpr hω) ((dist_pi_lt_iff hε).mpr fun i =>
    lt_of_not_ge fun hi => hn (Set.mem_iUnion.mpr ⟨i, hi⟩))

variable [IsProbabilityMeasure P]

theorem deterministic_plus {c : ℕ → ℝ} {d : ℝ} (hc : Tendsto c atTop (𝓝 d))
    {X : ℕ → Lp ℝ 2 P} {Y : Lp ℝ 2 P} (h : Tendsto X atTop (𝓝 Y))
    {A : ℕ → Ω → ℝ} {B : Ω → ℝ}
    (ha : ∀ n, ∀ᵐ ω ∂P, A n ω = c n + X n ω)
    (hb : ∀ᵐ ω ∂P, B ω = d + Y ω) : TendstoInMeasure P A atTop B := by
  have hdet := ((Lp.constL 2 P ℝ : ℝ →L[ℝ] Lp ℝ 2 P).continuous.tendsto d).comp hc
  have ht : Tendsto (fun n => Lp.const 2 P (c n) + X n) atTop (𝓝 (Lp.const 2 P d + Y)) :=
    hdet.add h
  refine (tendstoInMeasure_of_tendsto_Lp ht).congr (fun n => ?_) ?_
  · filter_upwards [Lp.coeFn_add (Lp.const 2 P (c n)) (X n), Lp.coeFn_const 2 P (c n),
      ha n] with ω hw hc' ha'
    exact hw.trans (by simp only [Pi.add_apply, hc', Function.const_apply, ha'])
  · filter_upwards [Lp.coeFn_add (Lp.const 2 P d) Y, Lp.coeFn_const 2 P d,
      hb] with ω hw hd hb'
    exact hw.trans (by simp only [Pi.add_apply, hd, Function.const_apply, hb'])

def observe (g : ℝ →ᵇ ℝ) (M : FiniteMeasure ℝ) := ∫ x, g x ∂(M : Measure ℝ)

theorem observation (ν : Measure ℝ) [IsFiniteMeasure ν] {v : ℝ} (hv : 0 < v)
    (g : ℝ →ᵇ ℝ) {M : ℕ → Ω → FiniteMeasure ℝ} {N : Ω → FiniteMeasure ℝ}
    {X : ℕ → Lp ℝ 2 P} {Y : Lp ℝ 2 P} (h : Tendsto X atTop (𝓝 Y))
    (ha : ∀ n, ∀ᵐ ω ∂P, observe g (M n ω) = factor (n+1) v ν g + X n ω)
    (hb : ∀ᵐ ω ∂P, observe g (N ω) =
      (∫ y, ∫ x, heatKernel v (x-y) * g x ∂volume ∂ν) + Y ω) :
    TendstoInMeasure P (fun n ω => observe g (M n ω)) atTop (fun ω => observe g (N ω)) :=
  deterministic_plus ((factor_limit ν hv g).comp (tendsto_add_atTop_nat 1)) h ha hb

theorem observations_joint {ι : Type*} [Fintype ι] (ν : ι → Measure ℝ)
    [∀ i, IsFiniteMeasure (ν i)] {v : ι → ℝ} (hv : ∀ i, 0 < v i) (g : ι → ℝ →ᵇ ℝ)
    {M : ι → ℕ → Ω → FiniteMeasure ℝ} {N : ι → Ω → FiniteMeasure ℝ}
    {X : ι → ℕ → Lp ℝ 2 P} {Y : ι → Lp ℝ 2 P} (h : ∀ i, Tendsto (X i) atTop (𝓝 (Y i)))
    (ha : ∀ i n, ∀ᵐ ω ∂P, observe (g i) (M i n ω) = factor (n+1) (v i) (ν i) (g i) + X i n ω)
    (hb : ∀ i, ∀ᵐ ω ∂P, observe (g i) (N i ω) =
      (∫ y, ∫ x, heatKernel (v i) (x-y) * g i x ∂volume ∂ν i) + Y i ω) :
    TendstoInMeasure P (fun n ω i => observe (g i) (M i n ω)) atTop
      (fun ω i => observe (g i) (N i ω)) :=
  finite_joint fun i => observation (ν i) (hv i) (g i) (h i) (ha i) (hb i)

end Unified.Theory12
