import L44.Origins

/-! The deterministic prefix argument from two single-domain heat
identities. The full signed PRM is retained on both sides before proving
any order at its atoms. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L δ M : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {I : ℝ × ℝ} {ξ ν : Ω → FiniteMeasure ℝ} {q r : Ω × ℝ≥0 × ℝ → ℝ}

open Unified.Theory11.BandClosure (freeK)
variable {d : ℝ}

/-- A single equation, imposed only on the original full open strip. -/
def DampedField (K : RowK) (T : ℝ≥0) (U : Set ℝ) (δ M L : ℝ)
    (c u : ℝ≥0 → Ω → ℝ → ℝ) (ξ : Law Ω) (q : Emission Ω) : Prop :=
  ∀ᵐ ω ∂P, Integrable (vecTest u ω) (box T univ) ∧
    ∀ᵐ z ∂box T univ, vecTest u ω z =
      origins (D.N ω) K (rate a δ L) T U δ M c u ξ q ω z +
      act (box T univ) (fun x y => rebate a δ L c ω x * spread K (rate a δ L) x y)
        (vecTest u ω) z

theorem compare_heat (V : Theory10.Window) (hd : 0 < d) (S : ℝ≥0)
    {b f g x y : ST → ℝ} (hm : Measurable b) (hb : ∀ z, 0 ≤ b z ∧ b z ≤ d)
    (hx : Integrable x (box S univ)) (hy : Integrable y (box S univ))
    (ho : ∀ᵐ z ∂box S univ, PosLe (f z) (g z))
    (hex : ∀ᵐ z ∂box S univ, x z = f z +
      act (box S univ) (fun p q => b p * spread (V.density Wiener) d p q) x z)
    (hey : ∀ᵐ z ∂box S univ, y z = g z +
      act (box S univ) (fun p q => b p * spread freeK d p q) y z) :
    ∀ᵐ z ∂box S univ, PosLe (x z) (y z) := by
  have hl := (spread_killed V hd S).scale hm hb
  have hr := (spread_free hd S).scale hm hb
  refine Cone.compare (rowLimit_lt hd S) hl.contract hr.contract ?_ hx hy ho hex hey
  intro w hi hn
  have hc := hr.apply_le
    (fun p q => PosLe.times ⟨(hb p).1,le_rfl⟩ (spread_le V d p q)) hi
    (f := w) (hn.mono fun _ h => ⟨h,le_rfl⟩)
  exact hc.mono fun _ h => h.2

theorem damped_prefix {K : RowK} (he : DampedField D K T U δ M L c u ξ q) :
    ∀ᵐ ω ∂P, ∀ S ≤ T, ∀ᵐ z ∂box S univ, vecTest u ω z =
      origins (D.N ω) K (rate a δ L) T U δ M c u ξ q ω z +
      act (box S univ) (fun x y => rebate a δ L c ω x * spread K (rate a δ L) x y)
        (vecTest u ω) z := by
  filter_upwards [he] with ω h S hS
  filter_upwards [ae_mono (box_mono hS _) h.2,box_strict S] with z hz ht
  rw [hz,box_cut K _ _ _ hS ht.le]

include hu hb hc in
theorem history_from_fields (hd : 0 < δ) (hn : ∀ t ω x, 0 ≤ c t ω x)
    (data : PairData F P I T ξ ν q r) (hp : PredictableField F v) (hs : Square P T univ v)
    (hx : DampedField D ((openInterval I).density Wiener) T U δ M L c u ξ q)
    (hy : DampedField D freeK T U δ M L c v ν r) :
    HistoryComparison D T U δ M c u v := by
  let V := openInterval I
  have hrate := rate_pos a hd hc.nonneg
  have ho := origins_le D hu hb hc V hrate hd M data hp hs (u := u)
  filter_upwards [hx,hy,damped_prefix D hx,damped_prefix D hy,ho] with ω hi hj he hf hl S hS hm
  have hmc : Measurable (vecTest c ω) := (vec_meas hc.pred).comp measurable_prodMk_left
  have hmr : Measurable (rebate a δ L c ω) :=
    measurable_const.sub (measurable_const.mul hmc)
  exact compare_heat V hrate S hmr (rebate_bounds hc a hd hn ω)
    (hi.1.mono_measure (box_mono hS _)) (hj.1.mono_measure (box_mono hS _))
    (hl S hS hm) (he S hS) (hf S hS)

include hu hb hc in
theorem pair_from_fields (hd : 0 < δ) (hn : ∀ t ω x, 0 ≤ c t ω x)
    (data : PairData F P I T ξ ν q r) (hp : PredictableField F v) (hs : Square P T univ v)
    (hx : DampedField D ((openInterval I).density Wiener) T U δ M L c u ξ q)
    (hy : DampedField D freeK T U δ M L c v ν r)
    (hr : DampedRead D ((openInterval I).test Wiener) T U δ M L c u ξ q)
    (ht : DampedRead D heatTest T U δ M L c v ν r) : StepFacts D I T U δ M L c u v ξ ν q r :=
  ⟨hy.mono fun _ e => e.1,history_from_fields D hu hb hc hd hn data hp hs hx hy,hr,ht⟩

end Unified.DotTakeover.L44
#print axioms Unified.DotTakeover.L44.compare_heat
#print axioms Unified.DotTakeover.L44.damped_prefix
#print axioms Unified.DotTakeover.L44.history_from_fields
#print axioms Unified.DotTakeover.L44.pair_from_fields
