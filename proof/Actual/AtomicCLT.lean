import Actual.Exponent
import Actual.CountSplit
import Mathlib.Probability.Independence.CharacteristicFunction
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def expTerm (d a t : ℝ) (k : ℕ) : ℂ :=
  let z := ((d*t:ℝ):ℂ) * Complex.I
  Complex.exp ((a:ℂ)*(2*(k:ℂ)^2*(Complex.exp (z/k) - 1 - z/k)))

theorem expTerm_lim (d a t : ℝ) :
    Tendsto (expTerm d a t) atTop (𝓝 (Complex.exp (-((d^2*a:ℝ):ℂ) * (t:ℂ)^2))) := by
  have h := (exp_limit (((d*t:ℝ):ℂ) * Complex.I)).const_mul (a:ℂ)
  rw [show (a:ℂ)*(((d*t:ℝ):ℂ) * Complex.I)^2 = -((d^2*a:ℝ):ℂ) * (t:ℂ)^2 by
    rw [mul_pow,Complex.I_sq];push_cast; ring] at h
  exact Complex.continuous_exp.continuousAt.tendsto.comp h

variable [IsProbabilityMeasure P] (D : MarkedPRM δ P F) (hk : 0 < k)

theorem atom_cf (A : NoiseSet) (d t : ℝ) :
    charFun (P.map (fun ω => d * (1/(k:ℝ)) * D.compensated (cyl δ hk A) ω)) t =
      expTerm d (volume.real A.carrier) t k := by
  let B := cyl δ hk A
  have he : ((intensity δ B.carrier).toNNReal:ℝ) = volume.real A.carrier * (2*(k:ℝ)^2) :=
    cyl_real δ hk A
  have h := poisson_cf (D.measurable B) (D.law B) (d*(1/(k:ℝ))) t
  refine h.trans ?_
  unfold expTerm
  congr 1
  rw [he,show (((d * (1 / (k:ℝ)) * t:ℝ):ℂ) * Complex.I) =
        ((d*t:ℝ):ℂ) * Complex.I / k by push_cast; ring]
  push_cast
  ring

omit [DecidableEq ι] in
theorem counts_indep (A : ι → Window δ) (ha : Pairwise (fun s t =>
    Disjoint (A s).carrier (A t).carrier)) : iIndepFun (fun i => D.count (A i)) P := by
  let e := Fintype.equivFin ι
  have h := (D.disjoint _ (A ∘ e.symm)
    (fun _ _ h => ha (e.symm.injective.ne h))).precomp e.injective
  simpa only [Function.comp_apply,e.symm_apply_apply] using h

theorem linear_cf (p : ι → Block) (w : ι → ℝ) (t : ℝ) :
    charFun (P.map (fun ω => ∑ i, w i * readBlock (Limit.raw D (atomic δ hk) ω) (p i))) t =
      ∏ s : ι → Bool, expTerm (weightSum w s) (volume.real (piece (band ∘ p) s).carrier) t k := by
  let B := fun s => cyl δ hk (piece (band ∘ p) s)
  let g := fun s (n : ℕ) => weightSum w s * (1/(k:ℝ)) * (n - (intensity δ).real (B s).carrier)
  let X := fun s => g s ∘ D.count (B s)
  have hg (s) : Measurable (g s) := .of_discrete
  have hm (s) : AEMeasurable (X s) P := ((hg s).comp (D.measurable _)).aemeasurable
  have hi : iIndepFun X P := (counts_indep D B (cyl_disjoint _ _ _)).comp g hg
  rw [Measure.map_congr (linear_split D hk p w)]
  change charFun (P.map (fun ω => ∑ s, X s ω)) t = _
  rw [hi.charFun_map_fun_sum_eq_prod hm,Finset.prod_apply]
  exact Finset.prod_congr rfl fun s _ => atom_cf D hk (piece (band ∘ p) s) (weightSum w s) t

end SHEClosed.Actual.Tight
