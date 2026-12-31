import Unified.DotTakeover.TerminalInterval.FluxMass
import CellContinuum

/-! Total mass under the actual cell embedding. The initial mass outside
the finite box is discarded only on the upper-bound side. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.TerminalInterval.StableMass
open Theory11 (Model Forever forever_order)
open Theory12 (sites seed tile tile_disjoint tile_length cellMeasure observe_cell continuous_cell)
open Theory12.DC30 (cells_mono)

variable {n : ℕ}

theorem seed_le (μ ν : FiniteMeasure ℝ) :
    seed n μ.toMeasure ≤ seed n (μ+ν).toMeasure := by
  intro i
  unfold seed
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold Measure.real
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  rw [FiniteMeasure.toMeasure_add,add_apply]
  exact le_self_add

theorem seed_difference_le (hn : 0 < n) (μ ν : FiniteMeasure ℝ) :
    (1/(n:ℝ)) * ((∑ i, seed n (μ+ν).toMeasure i) -
      ∑ i, seed n μ.toMeasure i) ≤ (ν.mass : ℝ) := by
  let A : sites n → Set ℝ := fun i => tile n i.val
  have hd : PairwiseDisjoint (↑(Finset.univ : Finset (sites n))) A := by
    intro i _ j _ h
    exact tile_disjoint hn (fun e => h (Subtype.ext e))
  have hm (i : sites n) (_ : i ∈ Finset.univ) : MeasurableSet (A i) := measurableSet_Ico
  have hh : 0 < 1/(n:ℝ) := by positivity
  calc
    _ = ∑ i : sites n, ν.toMeasure.real (A i) := by
      rw [← Finset.sum_sub_distrib,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [seed,A,FiniteMeasure.toMeasure_add,measureReal_def,add_apply,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      rw [← sub_div,add_sub_cancel_left,mul_div_cancel₀ _ hh.ne']
    _ = ν.toMeasure.real (⋃ i ∈ (Finset.univ : Finset (sites n)), A i) :=
      (measureReal_biUnion_finset hd hm).symm
    _ ≤ ν.toMeasure.real univ := measureReal_mono (subset_univ _)
    _ = _ := by rw [measureReal_def,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal]

theorem cell_mass (hn : 0 < n) {x : Theory11.State (sites n)} (hx : 0 ≤ x) :
    ((cellMeasure hn x).mass : ℝ) = (1/(n:ℝ)) * ∑ i, x i := by
  let g : ℝ →ᵇ ℝ := 1
  have e := observe_cell hn x hx g
  have h1 (η : FiniteMeasure ℝ) : Theory12.observe g η = (η.mass:ℝ) := by
    change (∫ _ : ℝ, (1:ℝ) ∂η.toMeasure) = _
    rw [integral_const,smul_eq_mul,mul_one,measureReal_def,← FiniteMeasure.ennreal_mass,
      ENNReal.coe_toReal]
  have h2 (i : ℤ) : (∫ z in tile n i, g z) = 1/(n:ℝ) := by
    change (∫ _ in tile n i, (1:ℝ)) = _
    rw [setIntegral_const,tile_length hn,smul_eq_mul,mul_one]
  rw [← h1,e,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => congrArg (· * x i) (h2 i.val)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α : Stable.Index} {N : Stable.MarkedPRM α P F} {M : Model (sites n)}
    {X Y : Ω → Theory11.Path (sites n)}

set_option maxHeartbeats 900000 in
theorem marked_cell_mass (hn : 0 < n) (μ ν : FiniteMeasure ℝ)
    (hx : Forever M N (fun _ => 0) (fun _ => seed n (μ+ν).toMeasure) X)
    (hy : Forever M N (fun _ => 0) (fun _ => seed n μ.toMeasure) Y)
    (t : ℝ≥0) (ψ : FiniteMeasure ℝ →ᵇ ℝ) (hp : ∀ η, 0 ≤ ψ η)
    (hd : Theory12.DC30.Decreases ψ) :
    let W := fun ω => cellMeasure hn (X ω t)
    let V := fun ω => cellMeasure hn (Y ω t)
    let G := fun ω => (((W ω).mass:ℝ) - (V ω).mass) * ψ (V ω)
    Integrable G P ∧ (0 ≤ᵐ[P] G) ∧
      (∫ ω, G ω ∂P) ≤ (ν.mass:ℝ) * ∫ ω, ψ (V ω) ∂P := by
  intro W V G
  let φ := fun x => ψ (cellMeasure hn x)
  have mφ : Measurable φ := (ψ.continuous.comp (continuous_cell hn)).measurable
  have dφ : Antitone φ := fun _ _ h => hd _ _ (cells_mono hn h)
  have hb : 0 ≤ seed n μ.toMeasure := fun _ => div_nonneg measureReal_nonneg (by positivity)
  have hba := seed_le (n:=n) μ ν
  have h := marked_mass_sign hba hb hx hy t t mφ dφ (fun _ => hp _)
    (C:=‖ψ‖) (fun _ => ψ.norm_coe_le_norm _)
  have hx0 := forever_order (isStoppingTime_const F 0) hy hx
  have hl : 0 ≤ 1/(n:ℝ) := by positivity
  let D := fun ω => ((∑ i, X ω t i) - ∑ i, Y ω t i) * φ (Y ω t)
  have eq : G =ᵐ[P] (fun ω => (1/(n:ℝ))*D ω) := by
    filter_upwards [hx0] with ω hw
    have ho := hw hba t bot_le
    have hy0 := ho.2 hb
    dsimp only [G,W,V,D,φ]
    rw [cell_mass hn (hy0.trans ho.1),cell_mass hn hy0,← mul_sub,mul_assoc]
  refine ⟨(h.1.const_mul _).congr eq.symm,?_,?_⟩
  · filter_upwards [hx0,eq] with ω hw he
    change 0 ≤ G ω
    rw [he]
    exact mul_nonneg hl (mul_nonneg (sub_nonneg.mpr
      (Finset.sum_le_sum fun i _ => (hw hba t bot_le).1 i)) (hp _))
  · rw [integral_congr_ae eq,integral_const_mul]
    refine (mul_le_mul_of_nonneg_left h.2 hl).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (seed_difference_le hn μ ν)
      (integral_nonneg fun _ => hp _)

end Unified.TerminalInterval.StableMass
