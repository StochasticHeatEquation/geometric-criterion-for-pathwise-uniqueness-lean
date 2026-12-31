import Group12Main.CubeLaw
import Group12Main.WindowPrice
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical
namespace SHEUnified.Group12.Slice
universe v
variable {K : Law} {α γ k b R L A d ε : ℝ} {μ ν : FM}


open SHEClosed.Actual.Regularity
variable {T : ℝ≥0} {t δ η : ℝ}

def sliceBudget (b k : ℝ) (μ : FM) : ℝ :=
  1 + (1 + b^(-k)*heatKernel (b*128) 0 + b^(-k)*heatKernel (b*256) 0) * (μ.mass:ℝ)

lemma charge_cont (b k : ℝ) : Continuous (sliceBudget b k) :=
  continuous_const.add (continuous_const.mul
    (NNReal.continuous_coe.comp FiniteMeasure.continuous_mass))

lemma mass_univ (μ : FM) : μ.toMeasure.real univ = (μ.mass:ℝ) := by
  rw [Measure.real,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal]

lemma charge_bounds (pb : 0 < b) (k : ℝ) (μ : FM) :
    1 ≤ sliceBudget b k μ ∧ μ.toMeasure.real univ ≤ sliceBudget b k μ ∧
    Unified.Local17.Physical.moment (focus b k 0 μ) 128 ≤ sliceBudget b k μ ∧
    Unified.Local17.Physical.moment (focus b k 0 μ) 256 ≤ sliceBudget b k μ := by
  have h (D : ℝ) (p : 0 < D) :
      Unified.Local17.Physical.moment (focus b k 0 μ) D ≤ b^(-k)*heatKernel (b*D) 0 * (μ.mass:ℝ) := by
    rw [focus_probe pb p μ k,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg pb.le _)
    have q := mul_pos pb p
    refine (integral_mono (moment_int μ q) (integrable_const _) (heatKernel_le_at_zero q)).trans_eq ?_
    rw [integral_const,smul_eq_mul,mass_univ,mul_comm]
  have a := h 128 (by norm_num)
  have c := h 256 (by norm_num)
  have a' := (tail_nonneg _ _).trans a
  have c' := (tail_nonneg _ _).trans c
  rw [mass_univ]
  unfold sliceBudget
  constructor
  · linarith [μ.mass.coe_nonneg]
  constructor
  · linarith
  constructor <;> linarith [μ.mass.coe_nonneg]

theorem charge_means (a : actualLaw.{0} K α γ) (T : ℝ≥0) (pb : 0 < b) (k : ℝ)
    {x : ℕ → FM} {y : FM} (tx : Tendsto x atTop (𝓝 y)) :
    ∃ B : ℝ, 0 < B ∧ (∀ n, Integrable (sliceBudget b k) (K T (x n))) ∧
      ∀ n, (∫ μ, sliceBudget b k μ ∂K T (x n)) ≤ B := by
  letI := (facts a).markov T
  obtain ⟨B,hB⟩ := (((charge_cont b k).tendsto y).comp tx).bddAbove_range
  have hb (n) : sliceBudget b k (x n) ≤ B := hB (mem_range_self n)
  refine ⟨B,zero_lt_one.trans_le ((charge_bounds pb k (x 0)).1.trans (hb 0)),?_,?_⟩
  · intro n
    exact (integrable_const _).fun_add ((mass_moments a T (x n)).1.const_mul _)
  intro n
  unfold sliceBudget
  have h := mass_moments a T (x n)
  rw [integral_add (integrable_const _) (h.1.const_mul _),integral_const,probReal_univ,
    one_smul,integral_const_mul,h.2]
  exact hb n

def calmSet (w : FM → ℝ) (t R δ η : ℝ) : Set FM :=
  {μ | w μ ≤ t^2 ∧ ∃ u, Calm R δ η u ∧ μ.toMeasure = Paths.densityMeasure u}

theorem actual_good (a : actualLaw.{0} K α γ) (ht : 0 < T)
    {x : ℕ → FM} {y : FM} (tx : Tendsto x atTop (𝓝 y))
    {S : Set ℝ} (cs : IsCompact S) (sx : ∀ n, (x n).toMeasure Sᶜ = 0)
    (w : FM → ℝ) (t R : ℝ) (pe : 0 < η) (pd : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n, GoodLaw (K T (x n)) w (calmSet w t R δ η) t d := by
  obtain ⟨q,H,L,pq,g,pl,frames⟩ := actual_frames a ht tx
  obtain ⟨M,m⟩ := (((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).tendsto y).comp
    tx).bddAbove_range
  have mass (n) : (x n).toMeasure.real univ ≤ M := (mass_univ _).trans_le (m (mem_range_self n))
  have ht' := NNReal.coe_pos.mpr ht
  obtain ⟨r,pr,h⟩ := uniform_averages cs (R+1) (fun u z => heatKernel T (u-z))
    ((continuous_heatKernel ht').comp (continuous_fst.sub continuous_snd))
    (measureReal_nonneg.trans (mass 0)) (half_pos pe)
  obtain ⟨J,hJ⟩ := exists_nat_gt (R+1)
  obtain ⟨s,ps,noise⟩ := noise_control (J := J) pq g pl (half_pos pe) (ENNReal.ofReal_pos.mpr pd)
  refine ⟨min r s,lt_min pr ps,?_⟩
  intro n
  obtain ⟨W⟩ := frames n
  letI := W.m
  letI := W.pr
  let bad := {ω | ∃ u z, |u| < (J:ℝ) ∧ |z| < (J:ℝ) ∧ dist u z < s ∧
    η/2 < dist (version W.S u ω) (version W.S z ω)}
  refine ⟨W.Ω,W.m,W.P,W.Y,bad,W.pr,W.my,W.law,noise W.inc,?_⟩
  filter_upwards [W.fixed] with ω fixed
  intro ok small
  refine ⟨small,fun u => (HeatStart.evolve (x n) T u + version W.S u ω).toNNReal,
    ⟨fixed.1,?_⟩,fixed.2⟩
  intro u hu z hz close
  obtain ⟨l,l'⟩ := lt_min_iff.mp close
  exact oscillation (h (x n).toMeasure (sx n) (mass n)
    (HeatStart.slice_integrable (x n) ht') u hu z hz l)
    (le_of_not_gt fun fail => ok ⟨u,z,box_radius hJ hu,box_radius hJ hz,l',fail⟩)

end SHEUnified.Group12.Slice
end

#check SHEUnified.Group12.Slice.charge_cont
#print axioms SHEUnified.Group12.Slice.charge_cont
#check SHEUnified.Group12.Slice.mass_univ
#print axioms SHEUnified.Group12.Slice.mass_univ
#check SHEUnified.Group12.Slice.charge_bounds
#print axioms SHEUnified.Group12.Slice.charge_bounds
#check SHEUnified.Group12.Slice.charge_means
#print axioms SHEUnified.Group12.Slice.charge_means
#check SHEUnified.Group12.Slice.actual_good
#print axioms SHEUnified.Group12.Slice.actual_good
