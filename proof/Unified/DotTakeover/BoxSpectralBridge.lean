import Unified.DotTakeover.BoxReturn
import Unified.Local17.ShortMoment

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal
namespace Unified.DotTakeover.BoxTail
open Unified.Local17 Unified.Local17.Physical
variable {K : Law} {k ρ : ℝ}

theorem weight_integrable {l m : ℝ} (hl : l ∈ Icc (1/8:ℝ) (3/4)) (hm : m ∈ Icc (6:ℝ) 8)
    {μ : FM} {b : ℝ} (hb : 0 < b) (h : heatRead K b μ) :
    Integrable (auxiliary l m) (full K k b μ) := by
  let : IsProbabilityMeasure (full K k b μ) := ⟨full_mass k μ h⟩
  have iy := (wide_short h hb k).1
  refine ((integrable_const (1:ℝ)).add iy).mono_nonneg (auxiliary_meas l m).aestronglyMeasurable
    (ae_of_all _ (auxiliary_nonneg l m)) (ae_of_all _ fun ν => ?_)
  have py := y_nonneg ν
  have pz := z_nonneg ν
  have h1 := Real.rpow_le_rpow_of_nonpos zero_lt_one
    (le_add_of_nonneg_right pz : 1 ≤ 1 + moment ν 1)
    (neg_nonpos.mpr (show 0 ≤ m by linarith [hm.1]))
  rw [Real.one_rpow] at h1
  unfold auxiliary
  refine (mul_le_of_le_one_right (Real.rpow_nonneg py l) h1).trans ?_
  rcases le_total (moment ν 128) 1 with lo | hi
  · exact (Real.rpow_le_one py lo (by linarith [hl.1] : 0 ≤ l)).trans
      (le_add_of_nonneg_right py)
  exact ((Real.rpow_le_rpow_of_exponent_le hi (by linarith [hl.2] : l ≤ 1)).trans_eq
      (Real.rpow_one _)).trans (le_add_of_nonneg_left zero_le_one)

theorem norm_bound_from_spectral {F : FM → ℝ} (hf : F 0 = 0)
    (nn : ∀ μ, 0 ≤ F μ)
    (unit : HasWeightedNorm Unified.Local17.Physical.V (fun x => F x.val) 1) :
    ∀ μ, 0 ≤ F μ ∧ F μ ≤ wide μ := by
  intro μ
  refine ⟨nn μ,?_⟩
  by_cases hz : μ = 0
  · rw [hz,hf]
    exact wide_nonneg _
  let a : Unified.Local17.Physical.State := ⟨μ,hz⟩
  have p := unit.bound (weight_pos yp zn (1/4) 8) a
  rw [one_mul,weight_formula,abs_of_nonneg (nn μ)] at p
  exact p

theorem box_eigenfunction_tail_from_spectral {F : FM → ℝ} (hf : F 0 = 0)
    (nn : ∀ μ, 0 ≤ F μ)
    (unit : HasWeightedNorm Unified.Local17.Physical.V (fun x => F x.val) 1)
    (hext : SpectralExtension F) :
    ∃ e : ℝ → ℝ, (∀ L, 0 ≤ e L) ∧ AntitoneOn e (Ioi 0) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ L μ, (Kbox L)ᶜ.indicator F μ ≤ e L * W μ :=
  box_eigenfunction_tail F (norm_bound_from_spectral hf nn unit) hf hext

theorem main_from_spectral (heat : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, heatRead K b μ)
    {C : ℝ} (hc : 0 ≤ C)
    (main : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus k b wide μ ≤ C*b^ρ*wide μ) :
    MainRead K k ρ := by
  refine ⟨C,hc,fun b hb μ => ?_⟩
  refine ⟨weight_integrable (k:=k) (l:=1/4) (m:=8) (by constructor<;>norm_num)
    (by constructor<;>norm_num) hb.1 (heat b hb μ),?_⟩
  rw [full_read wide_meas]
  exact main b hb μ

theorem wider_from_spectral (heat : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, heatRead K b μ)
    {C : ℝ} (hc : 0 ≤ C)
    (family : ∀ l ∈ Icc (1/8:ℝ) (3/4), ∀ m ∈ Icc (6:ℝ) 8,
      ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ,
      readQ K focus k b (auxiliary l m) μ ≤ C*b^ρ*(wide μ+auxiliary l m μ)) :
    WiderRead K k ρ := by
  intro l hl m hm
  refine ⟨C,hc,fun b hb μ => ⟨weight_integrable hl hm hb.1 (heat b hb μ),?_⟩⟩
  rw [full_read (auxiliary_meas l m)]
  exact family l hl m hm b hb μ

theorem eigen_from_spectral (heat : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, heatRead K b μ)
    {F : FM → ℝ} (mf : Measurable F) (hF : ∀ μ, 0 ≤ F μ ∧ F μ ≤ wide μ)
    (eigen : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus k b F μ = b^ρ*F μ) :
    EigenRead K k ρ F := by
  intro b hb μ
  have hi : Integrable wide (full K k b μ) :=
    weight_integrable (l:=1/4) (m:=8) (by constructor<;>norm_num) (by constructor<;>norm_num)
      hb.1 (heat b hb μ)
  refine ⟨hi.mono_nonneg mf.aestronglyMeasurable (ae_of_all _ fun ν => (hF ν).1)
    (ae_of_all _ fun ν => (hF ν).2),?_⟩
  rw [full_read mf]
  exact eigen b hb μ

/-- Q_b here is exactly readQ K focus k b, using the actual law
state at time 1-b and the manuscript focus map. The only unpaid input
is the exact same F, ρ from spectral; all required integrabilities are
proved from the ordinary heat mean, not introduced as assumptions. -/
theorem box_return_from_spectral [∀ t, IsMarkovKernel (K t)]
    (heat : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, heatRead K b μ)
    {F : FM → ℝ} (mf : Measurable F) (hf : F 0 = 0) (nn : ∀ μ, 0 ≤ F μ)
    (unit : HasWeightedNorm Unified.Local17.Physical.V (fun x => F x.val) 1)
    (hext : SpectralExtension F) (pos : positiveBoxes F)
    (eigen : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus k b F μ = b^ρ*F μ)
    {C0 C : ℝ} (hc0 : 0 ≤ C0) (hc : 0 ≤ C)
    (main : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus k b wide μ ≤ C0*b^ρ*wide μ)
    (family : ∀ l ∈ Icc (1/8:ℝ) (3/4), ∀ m ∈ Icc (6:ℝ) 8,
      ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ,
        readQ K focus k b (auxiliary l m) μ ≤ C*b^ρ*(wide μ+auxiliary l m μ))
    {A : ℝ} (hA : 0 < A) (hne : (Kbox A).Nonempty) :
    ∃ L cA : ℝ, 0 < L ∧ 0 < cA ∧ ∀ b ∈ Ioc (0:ℝ) 1,
      cA*b^ρ ≤ sInf ((fun μ => readQ K focus k b ((Kbox L).indicator fun _ => (1:ℝ)) μ) '' Kbox A) := by
  have hF := norm_bound_from_spectral hf nn unit
  exact box_return_inf F mf hF hf hext pos (eigen_from_spectral heat mf hF eigen)
    (main_from_spectral heat hc0 main) (wider_from_spectral heat hc family) hA hne

#print axioms box_eigenfunction_tail_from_spectral
#print axioms box_return_from_spectral
end Unified.DotTakeover.BoxTail
