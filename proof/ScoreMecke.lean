import MarkedOccupy

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

open Unified.Stable
variable [F.IsComplete P] [F.IsRightContinuous] {α : Stable.Index} {N : MarkedPRM α P F}
    {I : Finset ℤ} {M : Model I} {x : Ω → State I} {s t T : ℝ≥0}
    {X Y : Ω → Unified.Theory11.Path I} {r : Ω → ℝ≥0} {K : ℝ} {S : Strip} {k : ℕ}

open Unified.Local16 (driver canonical_l1 cost_cover)
variable {b a : State I} {R : ℝ≥0 → Ω → ℝ} {H : Ω → ℝ≥0 → ℝ → ℝ}
    {G : Measure Stable.Point → ℝ} {C : ℝ}

structure CausalRate (w : Measure Stable.Point × Stable.Point → ℝ) : Prop where
  measurable : Measurable w
  nn : ∀ ν p, 0 ≤ w (ν,p)
  unchanged : ∀ ν (p q : Stable.Point), q.1 ≤ p.1 → w (ν + Measure.dirac p,q) = w (ν,q)

variable {w : Measure Stable.Point × Stable.Point → ℝ}

theorem price_intensity (N : MarkedPRM α P F) (A : Stable.Window α) (h : CausalRate w)
    (hk : ∀ ν p, ‖w (ν,p)‖ ≤ K) :
    Integrable (fun ω => DotCM.Cells.mass A (fun p => w (N.N ω,p)) (intensity α)) P := by
  have hn : Measurable N.N := Measure.measurable_of_measurable_coe _ N.eval
  let ρ := (intensity α).restrict A.carrier
  have : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr A.finite
  have hm : Measurable (fun z : Ω × Stable.Point => w (N.N z.1, z.2)) :=
    h.measurable.comp ((hn.comp measurable_fst).prodMk measurable_snd)
  exact (Integrable.of_bound (μ := P.prod ρ) hm.aestronglyMeasurable K
    (ae_of_all _ (fun z => hk (N.N z.1) z.2))).integral_prod_left

set_option maxHeartbeats 700000 in
theorem causal_mecke (N : MarkedPRM α P F) (A : Stable.Window α) (h : CausalRate w)
    (hk : ∀ ν p, ‖w (ν,p)‖ ≤ K) {Y : Ω → ℝ} (hi : Integrable Y P)
    (hY : ∀ᵐ ω ∂P, Y ω = DotCM.Cells.mass A (fun p => w (N.N ω,p)) (N.N ω) -
      DotCM.Cells.mass A (fun p => w (N.N ω,p)) (intensity α))
    (hg : Measurable G) (hp : ∀ ν, 0 ≤ G ν) (hb : ∀ ν, ‖G ν‖ ≤ C)
    (ho : ∀ᵐ p ∂intensity α, ∀ᵐ ω ∂P, G (N.N ω + Measure.dirac p) ≤ G (N.N ω)) :
    (∫ ω, Y ω * G (N.N ω) ∂P) ≤ 0 := by
  let X := fun ω => DotCM.Cells.mass A (fun p => w (N.N ω,p)) (N.N ω)
  let U := fun ω => DotCM.Cells.mass A (fun p => w (N.N ω,p)) (intensity α)
  have hU : Integrable U P := price_intensity N A h hk
  have hX : Integrable X P := (hi.add hU).congr (hY.mono fun ω hw => by
    change Y ω + U ω = X ω
    rw [hw]; exact sub_add_cancel ..)
  have hn : Measurable N.N := Measure.measurable_of_measurable_coe _ N.eval
  have hq {f : Ω → ℝ} (hf : Integrable f P) : Integrable (fun ω => f ω * G (N.N ω)) P :=
    hf.mul_bdd (hg.comp hn).aestronglyMeasurable (ae_of_all _ fun ω => hb (N.N ω))
  let Z := fun z : Stable.Point × Measure Stable.Point =>
    ENNReal.ofReal (w (z.2,z.1)) * ENNReal.ofReal (G z.2)
  have hz : Measurable Z := (h.measurable.comp (measurable_snd.prodMk measurable_fst)).ennreal_ofReal.mul
    (hg.comp measurable_snd).ennreal_ofReal
  have hz' : Measurable (fun z : Ω × Stable.Point => Z (z.2,N.N z.1)) :=
    hz.comp (measurable_snd.prodMk (hn.comp measurable_fst))
  have eq (ω : Ω) (ρ : Measure Stable.Point) (hρ : ρ A.carrier ≠ ∞) :
      ENNReal.ofReal (DotCM.Cells.mass A (fun p => w (N.N ω,p)) ρ * G (N.N ω)) =
        ∫⁻ p in A.carrier, Z (p,N.N ω) ∂ρ := by
    have hm : Measurable (fun p => w (N.N ω,p)) :=
      h.measurable.comp (measurable_const.prodMk measurable_id)
    rw [ENNReal.ofReal_mul (mass_pos A _ (h.nn _) _),
      mass_ofReal A _ hm (h.nn _) (hk _) _ hρ,← lintegral_mul_const _ hm.ennreal_ofReal]
  have le : (∫ ω, X ω * G (N.N ω) ∂P) ≤ ∫ ω, U ω * G (N.N ω) ∂P := by
    have hpos (ω) (ρ : Measure Stable.Point) :
        0 ≤ DotCM.Cells.mass A (fun p => w (N.N ω,p)) ρ * G (N.N ω) :=
      mul_nonneg (mass_pos A _ (h.nn _) _) (hp _)
    apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (fun ω => hpos ω (intensity α)))).mp
    rw [ofReal_integral_eq_lintegral_ofReal (hq hX) (ae_of_all _ fun ω => hpos ω (N.N ω)),
      ofReal_integral_eq_lintegral_ofReal (hq hU) (ae_of_all _ fun ω => hpos ω (intensity α))]
    rw [lintegral_congr_ae ((Insertion.window_finite N A).mono fun ω hf => eq ω _ hf),
      lintegral_congr_ae (ae_of_all P fun ω => eq ω _ A.finite),Insertion.mecke N A hz]
    have : IsFiniteMeasure ((intensity α).restrict A.carrier) := isFiniteMeasure_restrict.mpr A.finite
    rw [lintegral_lintegral_swap (f := fun ω p => Z (p,N.N ω)) hz'.aemeasurable]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae ho] with p he
    apply lintegral_mono_ae
    filter_upwards [he] with ω hω
    dsimp only [Z]
    rw [h.unchanged _ p p le_rfl]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hω) _
  refine le_trans (le_of_eq (b := ∫ ω, X ω * G (N.N ω) - U ω * G (N.N ω) ∂P) ?_) ?_
  · apply integral_congr_ae
    filter_upwards [hY] with ω hw
    rw [hw,sub_mul]
  · rw [integral_sub (hq hX) (hq hU)]
    exact sub_nonpos.mpr le

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.price_intensity
#print axioms Unified.Theory12.DC30.price_intensity
#check Unified.Theory12.DC30.causal_mecke
#print axioms Unified.Theory12.DC30.causal_mecke
