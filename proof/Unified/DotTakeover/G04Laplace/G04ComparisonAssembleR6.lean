import Unified.DotTakeover.G04Laplace.G04FixedCompareActualR1
import Unified.DotTakeover.G04Laplace.G04ForwardZeroIntegralR3
import Unified.DotTakeover.G04Laplace.G04DualZeroIntegralR4
import Unified.DotTakeover.G04Laplace.G04WindowActualR2
import Unified.DotTakeover.G04Laplace.G04ZeroGapIntegralR5
import Unified.DotTakeover.G04Laplace.G04TerminalCompareR3
import Unified.DotTakeover.G04Laplace.G04ShiftTVFiniteR3
import Unified.DotTakeover.G04Laplace.G04FinalAlgebraR1
open MeasureTheory Set Filter Unified SheTheorem
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
namespace G04.Dual.Grid
open Smooth CompareBound

variable {Ω : Type*} {E : Type} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} {Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} {G : Filtration ℝ≥0 mE} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {V : Paths.Process E} {v : Paths.Field E} {η : E → WithTop ℝ≥0}
    {R T r a : ℝ≥0} {B : Set Ω} {α γ ε L C q K : ℝ} {b : Branch}
    {μ : Iterate.Space} {ν₀ : FiniteMeasure ℝ} {J : E → List Hit}
    [G.IsRightContinuous] [G.IsComplete Q]

theorem actual_comparison_from_fixed (path : Paths.PathData P F α ν₀ X u)
    {f : ℝ →ᵇ ℝ} (hf : ∀ x, 0 ≤ f x) (hfi : Integrable f)
    (hs : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (hμ : μ.toMeasure = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (ho : Outcome Q G f μ V v η J α γ b ε L C T)
    (hT : 0 < T) (hTR : T < R) (ha : 0 < a) (hRT : R-T = r+a)
    (hB : MeasurableSet B) (hq : b.index < q) (hqα : q < α) (hK : 0 ≤ K)
    (hm : WindowMoments P X u R T q K)
    (hTV : (∫⁻ ω, SHEClosed.Actual.variation (X r ω) (X (r+a) ω) a ∂P) ≠ ∞)
    (hfixed : ∀ h : ℝ, 0 < h → h < 1 →
      let σ := first η T α v C
      let A₀ := stateExpectation P Q B univ h (X R) (V 0)
      let A₁ := stateExpectation P Q B (aliveEvent σ T) h (X (R-T)) (V T)
      let D := ∫⁻ ζ, ∫⁻ p, fixedDualRead P B X V R b ε h ζ p ∂occ α v σ T ζ ∂Q
      let F' := ∫⁻ s in Ioc (0:ℝ) (T:ℝ), fixedForwardRead P Q B X u V σ R α b.index h s
      A₀+D ≤ A₁+F'+Q (aliveEvent σ T)ᶜ ∧ A₁+F' ≤ A₀+D) :
    let σ := first η T α v C
    let A₀ := ∫⁻ ω in B, ENNReal.ofReal (Real.exp (-(∫ x, f x ∂(X R ω).toMeasure))) ∂P
    let A₁ := stateExpectation P Q B (aliveEvent σ T) a (X r) (V T)
    |A₀.toReal-A₁.toReal| ≤ Q.real {ζ | σ ζ ≤ T} +
      b.gapConst q*ε^(q-b.index)*K*C +
      ‖f‖*(∫⁻ ω, SHEClosed.Actual.variation (X r ω) (X (r+a) ω) a ∂P).toReal := by
  intro σ A₀ A₁
  let D := zeroDualPhysical P Q B u v σ R T b α ε
  let F' := zeroForwardTarget P Q B u v σ R T α b.index
  let dead := Q (aliveEvent σ T)ᶜ
  let tv := ENNReal.ofReal ‖f‖ * (∫⁻ ω, SHEClosed.Actual.variation (X r ω) (X (r+a) ω) a ∂P)
  let gap := ENNReal.ofReal (b.gapConst q*ε^(q-b.index))*ENNReal.ofReal K*ENNReal.ofReal C
  let A₀n (n : ℕ) := stateExpectation P Q B univ (zeroLag (n+1)) (X R) (V 0)
  let A₁n (n : ℕ) := stateExpectation P Q B (aliveEvent σ T) (zeroLag (n+1)+(a:ℝ)) (X r) (V T)
  let Dn (n : ℕ) := ∫⁻ ζ, ∫⁻ p, fixedDualRead P B X V R b ε (zeroLag (n+1)) ζ p ∂occ α v σ T ζ ∂Q
  let Fn (n : ℕ) := ∫⁻ s in Ioc (0:ℝ) (T:ℝ), fixedForwardRead P Q B X u V σ R α b.index (zeroLag (n+1)) s
  have h0 : Tendsto A₀n atTop (𝓝 A₀) :=
    (tendsto_add_atTop_iff_nat 1).mpr (initial_state_zeroLag path.adapted f hf hfi hμ ho.raw.start)
  have h1 : Tendsto A₁n atTop (𝓝 A₁) :=
    (tendsto_add_atTop_iff_nat 1).mpr (smoothed_terminal_zeroLag path.adapted ho.raw.adapted ha)
  have hD : Tendsto Dn atTop (𝓝 D) :=
    (tendsto_add_atTop_iff_nat 1).mpr (actual_dual_zeroLag path ho.raw hT hTR hq hqα hK hB hm.pred hm.smooth)
  have hF : Tendsto Fn atTop (𝓝 F') :=
    (tendsto_add_atTop_iff_nat 1).mpr (actual_forward_zeroLag path ho.raw hT hTR hq hK hm.pred)
  have hle (n : ℕ) : A₀n n+Dn n ≤ A₁n n+Fn n+dead+tv := by
    have hh := hfixed (zeroLag (n+1)) (zeroLag_pos _) (zeroLag_succ_lt_one n)
    have ht := actual_terminal_TV_compare (B:=B) (r:=r) path hf hs hμ ho ha (zeroLag_pos (n+1))
    have hh₁ : A₀n n+Dn n ≤ stateExpectation P Q B (aliveEvent σ T) (zeroLag (n+1)) (X (r+a)) (V T)+Fn n+dead :=
      by simpa only [A₀n,Dn,Fn,dead,hRT] using hh.1
    calc
      _ ≤ _ := hh₁
      _ ≤ (A₁n n+tv)+Fn n+dead := by gcongr; exact ht.1
      _ = _ := by ac_rfl
  have hge (n : ℕ) : A₁n n+Fn n ≤ A₀n n+Dn n+tv := by
    have hh := hfixed (zeroLag (n+1)) (zeroLag_pos _) (zeroLag_succ_lt_one n)
    have ht := actual_terminal_TV_compare (B:=B) (r:=r) path hf hs hμ ho ha (zeroLag_pos (n+1))
    have hh₂ : stateExpectation P Q B (aliveEvent σ T) (zeroLag (n+1)) (X (r+a)) (V T)+Fn n ≤ A₀n n+Dn n :=
      by simpa only [A₀n,Dn,Fn,hRT] using hh.2
    calc
      _ ≤ (stateExpectation P Q B (aliveEvent σ T) (zeroLag (n+1)) (X (r+a)) (V T)+tv)+Fn n := by gcongr; exact ht.2
      _ = (stateExpectation P Q B (aliveEvent σ T) (zeroLag (n+1)) (X (r+a)) (V T)+Fn n)+tv := by ac_rfl
      _ ≤ _ := by gcongr
  have hle' : A₀+D ≤ A₁+F'+dead+tv := le_of_tendsto_of_tendsto (h0.add hD)
    (((h1.add hF).add tendsto_const_nhds).add tendsto_const_nhds) (Eventually.of_forall hle)
  have hge' : A₁+F' ≤ A₀+D+tv := le_of_tendsto_of_tendsto (h1.add hF)
    ((h0.add hD).add tendsto_const_nhds) (Eventually.of_forall hge)
  have hg := actual_zero_gap (B:=B) path.predictable ho.raw hTR.le hq hqα hK hm.pred
  have hA0 : A₀ ≠ ∞ := by
    apply ne_top_of_le_ne_top (b:=1) (by simp)
    calc
      _ ≤ ∫⁻ ω in B, (1:ℝ≥0∞) ∂P :=
        lintegral_mono fun ω => ENNReal.ofReal_le_one.mpr
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg hf)))
      _ ≤ 1 := by rw [lintegral_const,one_mul]; exact ((Measure.le_iff.mp Measure.restrict_le_self) univ MeasurableSet.univ).trans_eq measure_univ
  have hA1 : A₁ ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top _ _) (stateExpectation_cap _ _ _)
  have hgf : gap ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have htvf : tv ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hTV
  have h := finite_comparison_cancel hA0 hA1 hg.2.2.2 hg.2.2.1 hgf (measure_ne_top _ _) htvf hle' hge' hg.1 hg.2.1
  have hg0 : 0 ≤ b.gapConst q*ε^(q-b.index) := mul_nonneg (gapConst_nonneg b hq) (Real.rpow_nonneg ho.raw.eps.1.le _)
  have hC := ho.raw.budget.le
  have hs' : (aliveEvent σ T)ᶜ = {ζ | σ ζ ≤ T} := by
    ext ζ
    change ¬ ((T:WithTop ℝ≥0) < σ ζ) ↔ σ ζ ≤ (T:WithTop ℝ≥0)
    exact not_lt
  have heq : (Q (aliveEvent σ T)ᶜ).toReal = Q.real {ζ | σ ζ ≤ T} := by
    rw [hs']
    rfl
  simpa only [heq,gap,tv,ENNReal.toReal_mul,ENNReal.toReal_ofReal hg0,
    ENNReal.toReal_ofReal hK,ENNReal.toReal_ofReal hC,ENNReal.toReal_ofReal (norm_nonneg _)] using h

end G04.Dual.Grid
#print axioms G04.Dual.Grid.actual_comparison_from_fixed
