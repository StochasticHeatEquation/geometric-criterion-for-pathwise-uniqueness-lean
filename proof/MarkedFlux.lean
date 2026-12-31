import GapBalance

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

open Unified.Stable.Laplace Unified.BridgeScale
variable {w : Measure Stable.Point × Stable.Point → ℝ}

set_option maxHeartbeats 750000 in
theorem marked_flux_sign (hba : b ≤ a) (hb : 0 ≤ b)
    (hx : Forever M N (fun _ => 0) (fun _ => a) X)
    (hy : Forever M N (fun _ => 0) (fun _ => b) Y) (i : I)
    (hst : s ≤ t) (v : ℝ≥0) {ψ : State I → ℝ}
    (hψ : Measurable ψ) (hd : Antitone ψ) (hp : ∀ x, 0 ≤ ψ x) (hc : ∀ x, ‖ψ x‖ ≤ C) :
    Integrable (fun ω => gapBalance M X Y i s t ω * ψ (Y ω v)) P ∧
      (∫ ω, gapBalance M X Y i s t ω * ψ (Y ω v) ∂P) ≤ 0 := by
  obtain ⟨U,hU,_⟩ := forever_increments hx i
  obtain ⟨V,hV,_⟩ := forever_increments hy i
  let A := fun ω => (X ω s i - Y ω s i) +
    (∫ r in Ioc s t, ‖gapFlux M X Y i ω r‖ ∂Unified.Theory11.clock)
  let Z := fun u ω => U u ω - V u ω - (U (min s u) ω - V (min s u) ω)
  have ha := hb.trans hba
  have hA : Integrable A P := ((coord_mean ha hx i s).1.sub (coord_mean hb hy i s).1).add
    (((heat_occ ha hx i s t).sub (heat_occ hb hy i s t)).norm.integral_prod_right)
  have eq := gap_balance_comp hba hx hy hU hV s t
  have hl : ∀ᵐ ω ∂P, ∀ u ≤ t, 0 ≤ A ω + Z u ω := by
    filter_upwards [gap_bound hba hx hy i s t,eq,
      forever_order (isStoppingTime_const F 0) hy hx] with ω hw he ho u hu
    by_cases hh : s ≤ u
    · exact (hw u hu hh).trans_eq (congrArg (fun x => A ω + x) (he u ⟨hh,hu⟩))
    · simp only [Z,min_eq_right (le_of_not_ge hh),sub_self,add_zero]
      exact add_nonneg (sub_nonneg.mpr ((ho hba s bot_le).1 i))
        (integral_nonneg fun _ => norm_nonneg _)
  let g := fun ν => ψ (flowMap M α (b,ν) v)
  have hg : Measurable g := hψ.comp ((measurable_pi_apply v).comp
    ((flowMap_measurable M α).comp (measurable_const.prodMk measurable_id)))
  have ho : ∀ᵐ p ∂intensity α, ∀ᵐ ω ∂P, g (N.N ω + Measure.dirac p) ≤ g (N.N ω) := by
    filter_upwards [add_one_order M b N v] with p h
    exact h.mono fun _ hm => hd hm
  have h := causal_bound (readGap_causal M α i s a b) (gap_representation hba hx hy i s)
    (gap_compensated hU hV s) t hA hl hg (fun _ => hp _) (fun _ => hc _) ho
  have he : (fun ω => gapBalance M X Y i s t ω * ψ (Y ω v)) =ᵐ[P]
      (fun ω => Z t ω * g (N.N ω)) := by
    filter_upwards [eq,read_zero M b N hy] with ω hw hz
    rw [hw t ⟨hst,le_rfl⟩,hz]
  exact ⟨h.1.congr he.symm,(integral_congr_ae he).trans_le h.2⟩

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.marked_flux_sign
#print axioms Unified.Theory12.DC30.marked_flux_sign
