import Unified.Local16.AncestorHighActual14

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open Unified.Local17.Physical (powerIndex)
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Ancestor14
open Exterior
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard

theorem power_half_admissible {α γ : ℝ} (a : RootAux.Admissible α γ) :
    1/2 ≤ powerIndex α γ := by
  have ha : 0 < α := zero_lt_one.trans a.lower
  have hγ : 0 < 1-γ := sub_pos.mpr a.sub
  have hp : 0 < α - α*γ := by rw [← mul_one_sub]; positivity
  unfold powerIndex
  apply (le_div_iff₀ (show 0 < 2*(α-α*γ) by positivity)).mpr
  nlinarith [a.upper,a.low]

theorem added_gap_mass (p : FM × FM) {M : ℝ} (hM : 0 < M)
    (π₀ : Measure ℝ) [IsProbabilityMeasure π₀]
    (hp : p.2.toMeasure = p.1.toMeasure + ENNReal.ofReal M • π₀) :
    (gap p).toMeasure.real univ = M := by
  have ho : p.1.toMeasure ≤ p.2.toMeasure := by
    rw [hp]
    exact Measure.le_add_right le_rfl
  rw [Measure.real,gap_eval p MeasurableSet.univ ho,hp,Measure.add_apply,
    Measure.smul_apply,(show π₀ univ = 1 from measure_univ),smul_eq_mul,mul_one,
    ENNReal.add_sub_cancel_left (measure_ne_top _ _),ENNReal.toReal_ofReal hM.le]

/-- All sufficiently large N, with constants chosen before the actual
physical regularized pair, time, center or any start. Only the named
original coarse and short-Laplace inputs enter; high and exterior are
proved above for the actual pair and original terminal scale. -/
theorem ancestors_uniform_physical {α γ C c : ℝ} (a : RootAux.Admissible α γ)
    (hC : 0 < C) (hc : 0 < c) :
    ∃ L C₃ c₀ : ℝ, 1 < L ∧ 1 ≤ C₃ ∧ 0 < c₀ ∧
    ∀ᶠ N : ℕ in atTop,
    ∀ {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
      {d : ClockRoot.Driver P F α} {b : Strong.Fixed α}
      {M : ℝ}, 0 < M → ∀ (π₀ : Measure ℝ) [IsProbabilityMeasure π₀]
      (p : FM × FM), p.2.toMeasure = p.1.toMeasure + ENNReal.ofReal M • π₀ →
      ∀ {X Y : Paths.Process Ω} {u v : Paths.Field Ω},
      SchemePath d b.scheme γ p.2 X u → SchemePath d b.scheme γ p.1 Y v →
      ∀ t : ℝ≥0, 1 ≤ t → t ≤ 2 → ∀ y : ℝ,
      ∀ {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
        {ρ : Measure E} [IsProbabilityMeasure ρ] {sol : Family E} {K : Laws E}
        {f : Reader E} {record : Ω → E},
        RepresentsFamily sol ρ K f → ReaderHeat ρ f → ReaderInitial ρ f →
        (∀ s : ℝ≥0, Nonempty (ShiftKit ρ f s)) →
        MeasurePreserving record P ρ →
        (∀ᵐ w ∂P, ∀ t, readState f p.2 t (record w) = X t w) →
        (∀ᵐ w ∂P, ∀ t, readState f p.1 t (record w) = Y t w) →
      let k := powerIndex α γ
      let a₀ := k+1/2
      let ζ := terminalScale a₀ N
      c ≤ (readerF ρ f (Metric.ball y (r N)) ζ t p.1 -
        readerF ρ f (Metric.ball y (r N)) ζ t p.2)/M →
      ∀ err : ℕ → ℝ, (∀ n < N-2, 0 ≤ err n) →
      (∀ n < N-2, ShortInput ρ f (Metric.ball y (r N)) ζ
        (gridRem N t n) (C*(h (n+3))^(-a₀)) (err n)) →
      c₀*(N:ℝ) - (∑ i ∈ late N, (2^(i-3):ℝ)*(err (i-3)/M))/C ≤
        ∑ i ∈ late N, (h i)^(-a₀) * physicalAncestorObs P X Y t M y L k C₃ i := by
  classical
  let k := powerIndex α γ
  let a₀ := k+1/2
  have ha₀ : 0 ≤ a₀ := by dsimp [a₀,k]; linarith [power_half_admissible a]
  obtain ⟨L,B,hL,hB,hbud⟩ := uniform_bad_budgets a₀ ha₀
  obtain ⟨C₃,K',hC₃,hK',hhigh⟩ := high_actual a hB
  refine ⟨L,C₃,c/(10*C),hL,hC₃,by positivity,?_⟩
  filter_upwards [hbud K' c hK' hc] with N hn
  intro Ω m P pr F cp rc d b M hM π₀ prπ p hp X Y u v hX hY t ht ht' y E mE sb ρ prρ sol K f record hf hh hz hkit hrecord hx hy k' a₀' ζ coarse err hErr hShort
  have ho : p.1.toMeasure ≤ p.2.toMeasure := by
    rw [hp]
    exact Measure.le_add_right le_rfl
  have hord := Strong.pathwise_order (d:=d) (b:=b) hY hX ho
  have hζ : 0 < ζ := terminalScale_pos _ _
  have ht₃ : h 3 < (t:ℝ) := by
    have htR : (1:ℝ) ≤ t := by exact_mod_cast ht
    norm_num [Exterior.h] <;> linarith
  have hm := added_gap_mass p hM π₀ hp
  let init := Classical.choice (hkit (gridStart t))
  let kit := fun n => Classical.choice (hkit (gridDur N t n))
  have hH := (hhigh (d:=d) (b:=b) hM π₀ p hp hX hY t ht ht' y N (by omega : 3 ≤ N)
    hf.measurable hrecord hx hy).trans hn.2.2
  have hadX := (Unified.TerminalInterval.weak_data (d:=d) (b:=b.scheme) hX).adapted
  have hadY := (Unified.TerminalInterval.weak_data (d:=d) (b:=b.scheme) hY).adapted
  have H := ancestors_finite hf hh hz p ho hn.1 ht₃ y k' C₃ hL hζ hM hC hc hm init kit
    coarse hn.2.1 hH err hErr hShort hX hY hadX hadY hrecord hx hy hord
  exact H.trans_eq (Finset.sum_congr rfl fun i _ => congrArg ((h i)^(-a₀') * ·)
    (ancestorObs_physical hf.measurable p t ht' hM y L k' C₃ i hX hY hadX hadY hrecord hx hy hord))

#print axioms power_half_admissible
#print axioms added_gap_mass
#print axioms ancestors_uniform_physical
end Unified.Local16.Ancestor14
