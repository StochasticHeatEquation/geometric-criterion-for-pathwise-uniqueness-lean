import DotBias6.LogGap
open Theory05.Walsh Theory05.Walsh.Grid
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6.LogGrid
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X q U b V c : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0}
  {C D a : ℝ} {x y : Ω → ℝ}


structure Data (F : Filtration ℝ≥0 m) (P : Measure Ω) (X q U b V c : ℝ≥0 → Ω → ℝ)
    (a C : ℝ) : Prop where
  pos : 0 < a
  mx : Bounded X q F P C
  mu : Bounded U b F P C
  mv : Bounded V c F P C
  add : ∀ᵐ ω ∂P, ∀ r, V r ω = X r ω + U r ω
  low : ∀ᵐ ω ∂P, ∀ r, a ≤ 1 + X r ω
  rel : ∀ᵐ ω ∂P, Slope (fun r => q r ω) (fun r => b r ω) (fun r => ((1+X r ω)⁻¹)^2) ∧
    Slope (fun r => q r ω) (fun r => c r ω) (fun r => (1+(1+X r ω)⁻¹)^2)

def invZ (X : ℝ≥0 → Ω → ℝ) (r : ℝ≥0) (ω : Ω) := (1+X r ω)⁻¹

theorem Data.adapted (h : Data F P X q U b V c a C) : Adapted F (invZ X) :=
  fun r => (measurable_const.add (h.mx.hx.1 r).measurable).inv

theorem Data.cont (h : Data F P X q U b V c a C) :
    ∀ᵐ ω ∂P, Continuous (fun r => invZ X r ω) := by
  filter_upwards [h.low,h.mx.paths] with ω hw hx
  exact (continuous_const.add hx.1).inv₀ (fun r => (h.pos.trans_le (hw r)).ne')

theorem Data.bounds (h : Data F P X q U b V c a C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᵐ ω ∂P, ∀ r,
      let z := invZ X r ω
      |z| ≤ D ∧ |1+z| ≤ D ∧ |z^2| ≤ D ∧ |(1+z)^2| ≤ D ∧ |z^2+z| ≤ D ∧ 1 ≤ D := by
  have ha := h.pos
  refine ⟨(1+a⁻¹)^2,sq_nonneg _,?_⟩
  filter_upwards [h.low] with ω hw r
  let z := invZ X r ω
  have hp : 0 ≤ z := (inv_pos.mpr (ha.trans_le (hw r))).le
  have hz : z ≤ a⁻¹ := one_div_le_one_div_of_le ha (hw r) |>.trans_eq (one_div a) |>
    (fun e => (one_div (1+X r ω)).symm.trans_le e)
  have hh := pow_le_pow_left₀ (show (0:ℝ) ≤ 1+z by positivity) (add_le_add le_rfl hz) 2
  change |z| ≤ _ ∧ |1+z| ≤ _ ∧ |z^2| ≤ _ ∧ |(1+z)^2| ≤ _ ∧ |z^2+z| ≤ _ ∧ _
  rw [abs_of_nonneg hp,abs_of_nonneg (show 0 ≤ 1+z by positivity),
    abs_of_nonneg (sq_nonneg _),abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (add_nonneg (sq_nonneg _) hp)]
  constructor
  · nlinarith
  exact ⟨by nlinarith,by nlinarith,hh,by nlinarith,by nlinarith⟩

#print axioms Data.bounds
end DotBias6.LogGrid
