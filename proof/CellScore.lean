import CellPast
import CellNormal
import CellInsert
import SHEUnified.R4.LatticeGaussianShift

/-! Exact rectangle, normalization and signed antitone test. Record
identification at the terminal time is only required almost surely. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open Unified.Stable Unified.Theory11 SHEClosed.Actual.Tight SHEUnified.R4
namespace DotCM.Cells
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {α : Index} {S : Finset ℤ} {a b v : ℝ≥0}

def zone (M : Model S) (i : S) : Set ℝ :=
  Ico ((i.val : ℝ)*M.l) (((i.val : ℝ)+1)*M.l)

def cell (M : Model S) (i : S) (a b : ℝ≥0) : NoiseSet where
  carrier := Ioc (a:ℝ) (b:ℝ) ×ˢ zone M i
  measurable := measurableSet_Ioc.prod measurableSet_Ico
  nonnegTime _ h := a.coe_nonneg.trans h.1.1.le
  finiteVolume := by
    rw [Measure.volume_eq_prod,Measure.prod_prod,zone,Real.volume_Ioc,Real.volume_Ico]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

theorem cell_pos (M : Model S) (i : S) (hab : a < b) :
    0 < volume.real (cell M i a b).carrier := by
  have hl : 0 < ((i.val:ℝ)+1)*M.l - (i.val:ℝ)*M.l := by linarith [M.hl]
  have ht : 0 < (b:ℝ)-(a:ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hab)
  rw [measureReal_def,cell,Measure.volume_eq_prod,Measure.prod_prod,zone,Real.volume_Ioc,
    Real.volume_Ico,ENNReal.toReal_mul,ENNReal.toReal_ofReal ht.le,ENNReal.toReal_ofReal hl.le]
  exact mul_pos ht hl

def amplitude (M : Model S) (i : S) (a b : ℝ≥0) (t : ℝ≥0) (y : ℝ) :=
  (Ioc a b ×ˢ zone M i).indicator (fun _ => (1:ℝ)) (t,y)

theorem payoff_bound {E : Type*} {d : E → ℝ} {C : ℝ} (hd : ∀ z, d z ∈ Icc 0 C)
    {Ψ : State S → ℝ} {K : ℝ} (hb : ∀ x, ‖Ψ x‖ ≤ K) (z : E) (x : State S) :
    ‖d z * Ψ x‖ ≤ C * K := by
  rw [norm_mul]
  have e : ‖d z‖ ≤ C := by rw [Real.norm_eq_abs,abs_of_nonneg (hd z).1]; exact (hd z).2
  exact mul_le_mul e (hb _) (norm_nonneg _) ((hd z).1.trans (hd z).2)

variable [F.IsComplete P] [F.IsRightContinuous]
    (M : Model S) (i : S) (hab : a < b) (hbv : b ≤ v)
    {D : Ω → ℝ} {C : ℝ} (hc : 0 ≤ C) (hD : ∀ᵐ ω ∂P, D ω ∈ Icc 0 C)
    {Ψ : State S → ℝ} (hΨ : Measurable Ψ) (hdec : Antitone Ψ) {K : ℝ} (hb : ∀ x, ‖Ψ x‖ ≤ K)

include hc hD hΨ hdec hb hab hbv in
theorem stable_cell_sign (N : MarkedPRM α P F)
    (hd : Measurable[aug P (MeasurableSpace.comap (oldMarks a ∘ N.N) inferInstance)] D)
    {I : ℝ≥0 → Ω → ℝ}
    (hi : Compensated N (Unified.Local16.driver (fun _ => amplitude M i a b)) I)
    {Y : Measure Point → State S} (hy : Measurable Y)
    {U : ℝ≥0 → Ω → State S} (hu : ∀ᵐ ω ∂P, U v ω = Y (N.N ω))
    (hins : ∀ᵐ p ∂intensity α, p.1 ∈ Ioc a b → p.2.1 ∈ zone M i → 0 < p.2.2 →
      ∀ᵐ ω ∂P, Y (N.N ω) ≤ Y (N.N ω + Measure.dirac p)) :
    (∫ ω, D ω * I b ω * Ψ (U v ω) ∂P) ≤ 0 := by
  have : P.IsComplete := Filtration.IsComplete.isComplete_measure F
  have hn : Measurable N.N := Measure.measurable_of_measurable_coe _ N.eval
  obtain ⟨d,md,bd,ed⟩ := past_factor ((measurable_oldMarks a).comp hn) hd hc hD
  let G := fun ν => d (oldMarks a ν) * Ψ (Y ν)
  have mg : Measurable G := (md.comp (measurable_oldMarks a)).mul (hΨ.comp hy)
  have eg : (fun ω => D ω * I b ω * Ψ (U v ω)) =ᵐ[P] (fun ω => I b ω * G (N.N ω)) := by
    filter_upwards [hu,ed] with ω h e
    rw [h,e]
    simp only [Function.comp_apply,G]
    ring
  rw [integral_congr_ae eg]
  have hm : Measurable (Function.uncurry (amplitude M i a b)) :=
    measurable_const.indicator (measurableSet_Ioc.prod measurableSet_Ico)
  have hp (t y) : 0 ≤ amplitude M i a b t y :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  refine stable_score N _ hm hp hi b G mg (fun ν => payoff_bound bd hb _ _) ?_
  filter_upwards [hins] with p h he hz
  have hmem : (p.1,p.2.1) ∈ Ioc a b ×ˢ zone M i := by
    by_contra hh
    exact he (indicator_of_notMem hh _)
  filter_upwards [h hmem.1 hmem.2 hz] with ω hω
  unfold G
  rw [oldMarks_insert a _ _ hmem.1.1]
  exact mul_le_mul_of_nonneg_left (hdec hω) (bd _).1

include hc hD hΨ hdec hb hab hbv in
theorem gaussian_cell_sign (W : WhiteNoise P F)
    (hd : Measurable[aug P (W.rawFiltration a)] D)
    {Z : S → ℝ≥0 → Ω → ℝ} (hw : ∀ j, CellBrownian P F (Z j))
    {Y : NoiseRecord → State S} (hy : Measurable Y)
    {U : ℝ≥0 → Ω → State S} (hu : GaussianGridSolution P F Z M.l M.e M.b 0 U)
    (he : ∀ᵐ ω ∂P, U v ω = Y (totalWhite W ω))
    (hupper : ∀ r : ℝ, 0 ≤ r →
      ∃ (V : ℝ≥0 → Ω → State S) (h : S → ℝ≥0 → ℝ),
        (∀ j t, 0 ≤ h j t) ∧ (∀ j, Measurable (h j)) ∧ (∀ j, ∃ L, ∀ t, h j t ≤ L) ∧
        GaussianGridSolution P F Z M.l M.e M.b h V ∧
        (∀ᵐ ω ∂P, ∀ j, U 0 ω j ≤ V 0 ω j) ∧
        (∀ᵐ ω ∂P, V v ω = Y (translate (r • unitCell (cell M i a b)) (totalWhite W ω)))) :
    (∫ ω, D ω * (Real.sqrt 2 * W.value (cell M i a b) ω) * Ψ (U v ω) ∂P) ≤ 0 := by
  have : P.IsComplete := Filtration.IsComplete.isComplete_measure F
  obtain ⟨d,md,bd,ed⟩ := past_factor ((left_meas a).comp (total_meas W))
    (hd.mono (aug_mono (raw_left W a)) le_rfl) hc hD
  let B := cell M i a b
  let G := fun w => d (leftRecord a w) * Ψ (Y w)
  have mg : Measurable G := (md.comp (left_meas a)).mul (hΨ.comp hy)
  have eg : (fun ω => D ω * (Real.sqrt 2 * W.value B ω) * Ψ (U v ω)) =ᵐ[P]
      fun ω => Real.sqrt 2 * (W.value B ω * G (totalWhite W ω)) := by
    filter_upwards [he,ed] with ω h e
    rw [h,e]
    simp only [Function.comp_apply,G]
    ring
  erw [integral_congr_ae eg,integral_const_mul]
  apply mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _)
  refine normal_score W B (cell_pos M i hab) G mg (fun w => payoff_bound bd hb _ _) ?_
  intro r hr
  obtain ⟨V,h,hh,hm,hs,hv,h0,hv'⟩ := hupper r hr
  obtain ⟨L,hL⟩ := M.lip
  have ho := common_cell_order hw M.hl (e_nonneg M) M.nonneg hL hh hm hs hu hv h0
  have ht : ∀ p ∈ B.carrier, (a:ℝ) < p.1 := fun _ e => e.1.1
  filter_upwards [ho,he,hv'] with ω hω e e'
  unfold G
  rw [oldWhite_shift ht,← e',← e]
  exact mul_le_mul_of_nonneg_left (hdec (hω v)) (bd _).1

end DotCM.Cells
#check @DotCM.Cells.gaussian_cell_sign
#print axioms DotCM.Cells.gaussian_cell_sign
#check @DotCM.Cells.stable_cell_sign
#print axioms DotCM.Cells.stable_cell_sign
