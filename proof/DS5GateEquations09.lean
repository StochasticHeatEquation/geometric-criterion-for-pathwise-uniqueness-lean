import DS5GateSource09

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16
open Unified.Local16.Strong (Fixed State)
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.Group11 SHEUnified.Group11.Source
open DotCM.Mix (raw4 restored_raw restore restore_mass sourceDiagnostics
  first_moment real_reading read_source outputBound supportedBox from_moments)
open scoped NNReal ENNReal ProbabilityTheory Unified.Conv
namespace DS5.Gate09
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
set_option maxHeartbeats 2000000
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F G : Filtration ℝ≥0 m} {Q H a K A h α γ q c C : ℝ}
    {p : Trial P F Q H a K A h} {Δ : Ω → State}
    {S : Kernel Ω Z} {Y : Paths.Process Ω} {L : ℝ≥0∞} {R : Ω → ℝ}
open Unified.Mild Unified.Gaussian Unified.Conv Unified.Stable
open scoped BoundedContinuousFunction

variable [G.IsComplete P] [G.IsRightContinuous]
    {v : Paths.Field Ω} {b₀ : ℝ≥0 → Ω → ℝ → ℝ}
    {J : ℝ≥0 → Ω → ℝ} {M : ℝ≥0 → Ω → Conv.Space}

/-- The two sides of the source estimate are obtained from actual
    normalized weak and mild equations. No pathwise UI is needed. -/
theorem white_statistics {W : WhiteNoise P G} {ι : Type*} [Countable ι]
    {basis₁ : HilbertBasis ι ℝ ℝ}
    (hg : G 0 = F (p.t-h.toNNReal)) (hh : 0 < h)
    (hγ : 1/(2:ℝ) ≤ γ) (hγ' : γ < 1) (hj : 2*γ < q) (hq : q < 2)
    (data : Moment.Data P G 2 γ q 1 S Y v b₀ J M)
    (j : Tail.Walsh W basis₁ data.coeff data.clock J)
    (k : Tail.Walsh W Conv.basis (Pair.heat_pred data.coeff 1)
      (Pair.heat_fin (by norm_num : (0:ℝ)<2) data.clock) M)
    (weak : Prefix S P Y 1 ((WhiteData.through W data.coeff data.energy).noise 1))
    (support : supportedBox P S)
    (src : DS5.Mass.Bounds P G q c C R)
    (eq : ∀ᵐ z ∂P, 0 < p.w z → (S z).real univ = R z)
    (scale : ∀ᵐ z ∂P, (Δ z).toMeasure = restore h a p.x (Y 1 z).toMeasure) :
    Statistics p Δ q c
      (outputBound (Pair.price 1 2 γ q (Pair.whiteK q)) (ENNReal.ofReal C)) :=
  statistics_of_source hg hh (by linarith : 1 ≤ q)
    ((data.adapted 1).mono (G.le 1) le_rfl)
    (DotCM.Mix.white_source_statistics (W:=W) (b:=basis₁)
      data hγ hγ' hj hq j k weak support) data.moment.ne src eq scale

theorem marked_statistics {i : Stable.Index} {D : MarkedPRM i P G}
    (hg : G 0 = F (p.t-h.toNNReal)) (hh : 0 < h)
    (hγ : 1/i.val ≤ γ) (hγ' : γ < 1) (hj : i.val*γ < q) (hq : q < i.val)
    (data : Moment.Data P G i.val γ q 1 S Y v b₀ J M)
    (j : Compensated D (markedSlice (fun ω s y => b₀ s ω y) 0 1 univ) J)
    (k : Tail.Jump Conv.basis D (Pair.heat 1 b₀) 0 1 univ M)
    (weak : ∀ {r : ℝ≥0}, r ≤ 1 → ∀ {φ}, IsTest φ →
      ∃ I, Compensated D (marked b₀ 1 (block 0 r φ)) I ∧
        ∀ᵐ ω ∂P, IntegrableOn (drift Y φ ω) (Ioc (0:ℝ) (r:ℝ)) volume ∧
          pair (Y r ω) φ = 1/2 * (∫ x in Ioc (0:ℝ) (r:ℝ), drift Y φ ω x)
            + (I 1 ω + ∫ z, block 0 r φ z ∂S ω))
    (support : supportedBox P S)
    (src : DS5.Mass.Bounds P G q c C R)
    (eq : ∀ᵐ z ∂P, 0 < p.w z → (S z).real univ = R z)
    (scale : ∀ᵐ z ∂P, (Δ z).toMeasure = restore h a p.x (Y 1 z).toMeasure) :
    Statistics p Δ q c
      (outputBound (Pair.price 1 i.val γ q (Pair.jumpK i q)) (ENNReal.ofReal C)) := by
  have hp : 1 ≤ q := ((div_le_iff₀' (zero_lt_one.trans i.property.1)).mp hγ).trans hj.le
  have stat := from_moments (zero_le_one.trans hp) support
    (Moment.jump (D:=D) data hγ hγ' hj hq j k weak)
  exact statistics_of_source hg hh hp ((data.adapted 1).mono (G.le 1) le_rfl)
    stat data.moment.ne src eq scale

#print axioms white_statistics
#print axioms marked_statistics
end DS5.Gate09
