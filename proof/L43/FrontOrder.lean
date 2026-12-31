import L43.PriorRead

/-! Compare the two physical bands up to a deterministic time. The input
test on atoms uses the whole closed band, while the heat convolution sees
only the open past of each field point. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.BandClosure
open Unified.Stable Unified.Tail SheTheorem Unified.Conv Unified.Couple.Lip
open Unified.Theory10 Unified.Group16Stop Unified.LinearInputs16
open SHEUnified.R2 Unified.Theory07.Killing
open Unified.DotTakeover.L44
open scoped Unified.Conv
set_option maxHeartbeats 900000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {δ M : ℝ} {u v c f : ℝ≥0 → Ω → ℝ → ℝ}
    {L : ℝ} (hc : Multiplier F U c L)

variable {n : ℕ} {I : Inserts F n} {ξ : Ω → FiniteMeasure ℝ}
    {K : RowK} {d : ℝ} {B : TestFamily} {V : Theory10.Window}

include hu in
omit [IsProbabilityMeasure P] m in
theorem samples_deposit {N : Measure Point} {ω : Ω} (hd : 0 < δ)
    (hn : ∀ t ω x, 0 ≤ c t ω x) (hs : S ≤ T)
    (ha : ∀ᵐ p ∂N, N {p} ≠ 0) (he : samples N T U δ M (in_order u v ω)) :
    DepositOrder N (active S U δ M) c u v ω := by
  filter_upwards [ae_restrict_of_ae ha,
    ae_restrict_mem (measurableSet_Ioc.prod (hu.prod measurableSet_Ioc))] with p hp h
  exact deposit_order (hd.trans h.2.2.1).le hn
    (he p ⟨⟨h.1.1,h.1.2.trans hs⟩,h.2⟩ hp)

theorem front_cut (hx : Front D K T U δ M L c u ξ I) (hS : S ≤ T) :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂box S univ, vecTest u ω z =
      (tableInput K (rate a δ L) T ξ I ω z +
        impulses (D.N ω) K (rate a δ L) T U δ M c u ω z) +
      act (box S univ) (fun x y => rebate a δ L c ω x *
        Unified.DotTakeover.L44.spread K (rate a δ L) x y) (vecTest u ω) z := by
  filter_upwards [hx] with ω h
  filter_upwards [ae_mono (box_mono hS _) h.2,box_strict S] with z hz ht
  rw [hz,box_cut K _ _ _ hS ht.le]

include hu hb hc in
theorem front_step (hd : 0 < δ) (hn : ∀ t ω x, 0 ≤ c t ω x)
    (hp : PredictableField F v) (hs : Square P T univ v)
    (hx : Front D (V.density Wiener) T U δ M L c u ξ I)
    (hy : Front D freeK T U δ M L c v ξ I) (hS : S ≤ T) :
    ∀ᵐ ω ∂P, samples (D.N ω) S U δ M (in_order u v ω) →
      ∀ᵐ p ∂box S univ, in_order u v ω p.1 p.2 := by
  have hrate := rate_pos a hd hc.nonneg
  filter_upwards [hx,hy,front_cut D hx hS,front_cut D hy hS,D.atomic_support,
    marks_finite D hu hb T hd M,deposit_mem D hu hb hc hd M hp hs] with ω hi hj he hf ha hf' hm hgo
  have hmc : Measurable (vecTest c ω) := (vec_meas hc.pred).comp measurable_prodMk_left
  have hmr : Measurable (rebate a δ L c ω) :=
    measurable_const.sub (measurable_const.mul hmc)
  have hdep := samples_deposit hu hd hn le_rfl ha hgo
  have hopen : DepositOrder (D.N ω) (Ioo 0 S ×ˢ U ×ˢ Ioc δ M) c u v ω :=
    ae_mono (Measure.restrict_mono_set _ (show Ioo 0 S ×ˢ U ×ˢ Ioc δ M ⊆
      active S U δ M from fun _ h => ⟨⟨h.1.1,h.1.2.le⟩,h.2⟩)) hdep
  refine compare_heat V hrate S hmr (rebate_bounds hc a hd hn ω)
    (hi.1.mono_measure (box_mono hS _)) (hj.1.mono_measure (box_mono hS _)) ?_ he hf
  filter_upwards [ae_mono (box_mono hS _) (table_input_le V hrate T ξ I ω),
    impulses_le hu V hrate hS hf' hm hopen] with z h₁ h₂
  exact h₁.plus h₂

end Unified.Theory11.BandClosure
