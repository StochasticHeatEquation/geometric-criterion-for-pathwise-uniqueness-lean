import L14Increment.WhiteDriver
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
open scoped BoundedContinuousFunction
variable {N : ℕ} {t : ℝ≥0} {r : ℝ} {g : Test} {x u : Paths.Field Ω} {p : Control F}

open Tight Local17.Physical PathSpace
variable {i : Option Stable.Index} {δ : FiniteMeasure ℝ}
    {hg : 1/orderedAlpha i ≤ γ ∧ γ < 1}

open SHEClosed.Actual.Limit 
open scoped RealInnerProductSpace

namespace WhiteSteps

def symbol (a : Stable.Index) (d t : ℝ) (n : ℕ) : ℂ :=
  let J := Band.white (k:=n+2) a (by omega)
  ∫ z, let y := ((d * t * J.layer.tag z : ℝ):ℂ) * Complex.I
       Complex.exp y - 1 - y ∂J.measure

def Compound (a : Stable.Index) : Prop :=
  ∀ {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    (D : MarkedPRM a P F) (n : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ι → Block) (w : ι → ℝ) (t : ℝ),
    charFun (P.map (fun ω => ∑ i, w i * readBlock
      (Limit.raw D (Band.white (k:=n+2) a (by omega)).layer ω) (p i))) t =
    ∏ s : ι → Bool, Complex.exp (((volume.real (piece (band ∘ p) s).carrier:ℝ):ℂ) *
      symbol a (weightSum w s) t n)

def Quadratic (a : Stable.Index) : Prop :=
  ∀ d t : ℝ, Tendsto (symbol a d t) atTop (𝓝 (-((d*t:ℝ):ℂ)^2))

theorem product_limit (hh : Quadratic a) {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : ι → NoiseSet) (w : ι → ℝ) (t : ℝ) :
    Tendsto (fun n => ∏ s : ι → Bool, Complex.exp
      (((volume.real (piece A s).carrier:ℝ):ℂ) * symbol a (weightSum w s) t n))
      atTop (𝓝 (Complex.exp (-((‖∑ i, w i • ind (A i)‖^2:ℝ):ℂ) * (t:ℂ)^2))) := by
  rw [piece_norm,Complex.ofReal_sum,← Finset.sum_neg_distrib,Finset.sum_mul,Complex.exp_sum]
  refine tendsto_finsetProd _ fun s _ => ?_
  apply Complex.continuous_exp.continuousAt.tendsto.comp
  convert (hh (weightSum w s) t).const_mul (((volume.real (piece A s).carrier:ℝ):ℂ)) using 2
  push_cast
  ring

theorem grid {Ω' : Type} [m' : MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {F' : Filtration ℝ≥0 m'} [F'.IsComplete P'] [F'.IsRightContinuous]
    (B : ℕ → MarkedPRM a P' F') (hc : Compound a) (hq : Quadratic a)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {R : Ω → ArrayR}
    (lim : TendstoInDistribution
      (fun n => Limit.raw (B n) (Band.white (k:=φ n+2) a (by omega)).layer)
      atTop R (fun _ => P') P) : GridLaw P R := by
  intro I hI p w
  classical
  let f : ArrayR → ℝ := fun A => ∑ i, w i * readBlock A (p i)
  have hf : Continuous f := by unfold f readBlock; fun_prop
  have ht := lim.continuous_comp hf
  apply Measure.ext_of_charFun
  funext t
  have he : (fun ω => ∑ i, w i * draw (R ω) (p i)) =
      (fun ω => (Real.sqrt 2)⁻¹ * (f ∘ R) ω) := by
    funext ω
    simp only [draw,Function.comp_apply,f,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he,charFun_map_mul_comp ht.aemeasurable_limit,gauss_scale]
  apply tendsto_nhds_unique (ht.tendsto_charFun _)
  refine ((product_limit hq (band ∘ p) w ((Real.sqrt 2)⁻¹ * t)).comp hφ.tendsto_atTop).congr'
    (Eventually.of_forall fun n => ?_)
  exact (hc (B n) (φ n) p w _).symm

end WhiteSteps

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.WhiteSteps.symbol
#print axioms SHEUnified.L14Increment.WhiteSteps.Compound
#print axioms SHEUnified.L14Increment.WhiteSteps.Quadratic
#print axioms SHEUnified.L14Increment.WhiteSteps.product_limit
#print axioms SHEUnified.L14Increment.WhiteSteps.grid
