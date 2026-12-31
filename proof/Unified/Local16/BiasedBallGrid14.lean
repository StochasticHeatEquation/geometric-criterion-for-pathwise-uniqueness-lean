import Unified.Local16.ShortLaplaceMarginal14
import Unified.Hit27.HitActual27
import Unified.Hit27.HitLaplace27

/- Reuse the ordinary fixed-cut adapter and marginalTerminal_eq_map from the
   Group 14 ordinary glue archive in a private namespace. No dependency on
   the special oscillation grid or its higher-level estimates. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace SHEG14.FirstHit.BallGrid
open Unified Unified.Stable Unified.Local16 Unified.Local16.Strong Unified.Local16.Window05
open G23.JointLaw (Regular WhiteLaw MarkedLaw Joint WhiteData MarkedData law path path_meas path_agrees whiteRecord white_meas)
open Group17.StableArray (fullArray fullArray_meas_filtered)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {X Y : Paths.Process Ω} {u w : Paths.Field Ω} {μ ν : State} {α γ d : ℝ}
    {E : Type} [MeasurableSpace E] {n : ℕ}

theorem marginalTerminal_eq_map {A : Ω → E} (hA : Measurable A)
    (data : Paths.WeakData P F α μ X u) {Q : State → ProbabilityMeasure (Joint E)}
    (hQ : law P μ X A = Q μ) (t : ℝ≥0) :
    marginalTerminal Q t μ = P.map (X t) := by
  unfold marginalTerminal
  rw [← hQ]
  change (P.map (fun ω => (path μ X ω,A ω))).map (fun z : Joint E => z.1.val t) = _
  have hm : Measurable (fun z : Joint E => z.1.val t) :=
    ((measurable_pi_apply t).comp measurable_subtypeVal).comp measurable_fst
  rw [Measure.map_map hm ((path_meas data).prodMk hA)]
  apply Measure.map_congr
  filter_upwards [path_agrees data] with ω hw
  exact hw t

def laplaceFunction (J : Set ℝ) (ζ : ℝ) : ℝ → ℝ := J.indicator (fun _ => ζ⁻¹)

theorem stateLaplace_eq_payoff (J : Set ℝ) (hJ : MeasurableSet J) (ζ : ℝ) (μ : State) :
    stateLaplace J ζ μ = Unified.Laplace30.payoff (laplaceFunction J ζ) μ := by
  unfold stateLaplace Unified.Laplace30.payoff Unified.Laplace30.obs laplaceFunction
  rw [integral_indicator hJ,setIntegral_const,smul_eq_mul]
  simp only [Measure.real,div_eq_mul_inv,neg_mul]

theorem generic_marginalF_value (Q : State → ProbabilityMeasure (Joint E))
    (K : ℝ≥0 → Unified.Laplace30.Terminal)
    (hmap : ∀ t μ, marginalTerminal Q t μ = K t μ)
    (J : Set ℝ) (hJ : MeasurableSet J) (ζ : ℝ) (t : ℝ≥0) (μ : State) :
    marginalF Q t ζ J μ = Unified.Laplace30.value (K t) (laplaceFunction J ζ) μ := by
  unfold marginalF Unified.Laplace30.value
  rw [hmap]
  exact integral_congr_ae (ae_of_all _ (stateLaplace_eq_payoff J hJ ζ))

theorem generic_short_grid_from_ordinary {sol : Family E} (Q : State → ProbabilityMeasure (Joint E))
    (hQ : ∀ μ, sol μ (Q μ)) (K : ℝ≥0 → Unified.Laplace30.Terminal)
    (hmap : ∀ t μ, marginalTerminal Q t μ = K t μ)
    (v : Fin n → ℝ≥0) (T : ℝ≥0) (J : Set ℝ) (hJ : MeasurableSet J) (ζ C err a : ℝ)
    (hShort : ∀ i, Unified.Hit27.ShortError (K (T-v i)) (laplaceFunction J ζ)
      ((T-v i:ℝ≥0):ℝ) a C err) :
    ShortLaplaceGrid sol v T J ζ C err a := by
  apply short_grid_from_marginal Q hQ hJ
  intro i l inc
  rw [generic_marginalF_value Q K hmap J hJ ζ,generic_marginalF_value Q K hmap J hJ ζ]
  exact hShort i l inc

def DriverShortGrid (D : ClockRoot.Driver P F α) (b : Local16.Strong.Fixed α)
    (γ : ℝ) (v : Fin n → ℝ≥0) (T : ℝ≥0) (J : Set ℝ) (ζ C err : ℝ) : Prop := by
  cases D with
  | white W =>
    exact ShortLaplaceGrid (WhiteLaw.{0} b.regular γ) v T J ζ C err (massPower 2 γ)
  | @marked a W =>
    exact ShortLaplaceGrid (MarkedLaw.{0} (α:=a) b.regular γ) v T J ζ C err (massPower a.val γ)

variable {L : ClockRoot.Driver P F α} {B : Local16.Strong.Fixed α}

theorem driver_short_grid_from_ordinary (hg : RootAux.Admissible α γ)
    (K : ℝ≥0 → Unified.Laplace30.Terminal) (hK : Unified.Hit27.Realized L B γ K)
    (v : Fin n → ℝ≥0) (T : ℝ≥0) (J : Set ℝ) (hJ : MeasurableSet J) (ζ C err : ℝ)
    (hShort : ∀ i, Unified.Hit27.ShortError (K (T-v i)) (laplaceFunction J ζ)
      ((T-v i:ℝ≥0):ℝ) (massPower α γ) C err) :
    DriverShortGrid L B γ v T J ζ C err := by
  cases L with
  | white W =>
    obtain ⟨Q,_,hQ,ρ,hρ,K₀,hK₀,f,hf,_,_,_,hActual⟩ := white_shared_kernel B.regular hg
    have hmap (t : ℝ≥0) (μ : State) : marginalTerminal Q t μ = K t μ := by
      obtain ⟨X,z,hX,hmap⟩ := hK μ
      have hX' : SHEClosed.Actual.Tight.Series.WhitePath W B.regular.val γ μ X z := hX
      rw [marginalTerminal_eq_map (white_meas W) hX'.data (hActual W hX').1 t,hmap]
    exact generic_short_grid_from_ordinary Q hQ K hmap v T J hJ ζ C err _ hShort
  | @marked a W =>
    obtain ⟨Q,_,hQ,ρ,hρ,K₀,hK₀,f,hf,_,_,_,hActual⟩ := marked_shared_kernel a B.regular hg
    have hmap (t : ℝ≥0) (μ : State) : marginalTerminal Q t μ = K t μ := by
      obtain ⟨X,z,hX,hmap⟩ := hK μ
      have hX' : SHEClosed.Actual.Tight.Series.MarkedPath W B.regular.val γ μ X z := hX
      rw [marginalTerminal_eq_map (fullArray_meas_filtered W .all) hX'.data (hActual W hX').1 t,hmap]
    exact generic_short_grid_from_ordinary Q hQ K hmap v T J hJ ζ C err _ hShort

/-- Literal arbitrary finite original grid and arbitrary adapted hit events.
The short-Laplace input uses the actual ordinary terminal law, not an
abstract reader. Both Gaussian and strict stable use the same proof,
and the remaining error is exactly exp(1) ζ err/m. -/
theorem biased_hit_low_mass_fixed_ordinary (hg : RootAux.Admissible α γ)
    (hX : SchemePath L B.scheme γ μ X u) (hY : SchemePath L B.scheme γ ν Y w)
    (hord : ν.toMeasure ≤ μ.toMeasure) (hd : 0 < d)
    (v : Fin n → ℝ≥0) (H : Fin n → Set Ω) (T : ℝ≥0) (J : Set ℝ)
    (hJ : MeasurableSet J) (ζ τ C err : ℝ) (hζ : 0 < ζ) (hτ : 0 < τ)
    (hC : 0 ≤ C) (herr : 0 ≤ err)
    (hv : Monotone v) (hH : ∀ i, MeasurableSet[F (v i)] (H i))
    (hvt : ∀ i, v i ≤ T)
    (hδ : ∀ i, τ ≤ ((T-v i:ℝ≥0):ℝ) ∧ ((T-v i:ℝ≥0):ℝ) ≤ 2*τ) (hT : T ≤ 2)
    (K : ℝ≥0 → Unified.Laplace30.Terminal) (hK : Unified.Hit27.Realized L B γ K)
    (hShort : ∀ i, Unified.Hit27.ShortError (K (T-v i)) (laplaceFunction J ζ)
      ((T-v i:ℝ≥0):ℝ) (massPower α γ) C err) :
    let Q := Bias.law P (ratio X Y d) 2
    (∫⁻ ω in hit H ∩ low X T J ζ, normalized X Y T (testOne J) ω ∂Q) ≤
      ENNReal.ofReal (Real.exp 1*ζ*C*τ^(-massPower α γ))*Q (hit H) +
      ENNReal.ofReal (Real.exp 1*ζ*(err/d)) := by
  have hs := driver_short_grid_from_ordinary hg K hK v T J hJ ζ C err hShort
  cases L with
  | white W =>
    exact biased_hit_low_mass_white W (b:=B.regular) hg hX hY hord hd hζ hJ hτ hC herr
      hv hH hvt hδ hT hs
  | marked W =>
    exact biased_hit_low_mass_marked W (b:=B.regular) hg hX hY hord hd hζ hJ hτ hC herr
      hv hH hvt hδ hT hs

#print axioms stateLaplace_eq_payoff
#print axioms generic_marginalF_value
#print axioms generic_short_grid_from_ordinary
#print axioms driver_short_grid_from_ordinary
#print axioms biased_hit_low_mass_fixed_ordinary
end SHEG14.FirstHit.BallGrid
