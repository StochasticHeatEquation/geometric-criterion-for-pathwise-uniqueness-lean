import Unified.Local16.AncestorOutput14
import Unified.DotTakeover.Ancestor.CanonicalHighWeight

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open Unified.Local17.Physical (powerIndex)
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Ancestor14
open Exterior
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard

theorem lag_coe (i : ℕ) : (Unified.AncestorGridTail.lag i : ℝ) = h i := by
  simp [Unified.AncestorGridTail.lag,h]

theorem lag_eq (i : ℕ) : Unified.AncestorGridTail.lag i = (h i).toNNReal := by
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (hp i).le,lag_coe]

/-- Original weighted-high-count for the actual canonical pair and
precisely the terminal scale and high event used by the ancestor tree. -/
theorem high_actual {α γ B : ℝ} (a : RootAux.Admissible α γ) (hB : 0 < B) :
    ∃ C₃ K : ℝ, 1 ≤ C₃ ∧ 0 ≤ K ∧
    ∀ {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
      {d : ClockRoot.Driver P F α} {b : Strong.Fixed α}
      {M : ℝ}, 0 < M → ∀ (π₀ : Measure ℝ) [IsProbabilityMeasure π₀]
      (p : FM × FM), p.2.toMeasure = p.1.toMeasure + ENNReal.ofReal M • π₀ →
      ∀ {X Y : Paths.Process Ω} {u v : Paths.Field Ω},
      SchemePath d b.scheme γ p.2 X u → SchemePath d b.scheme γ p.1 Y v →
      ∀ t : ℝ≥0, 1 ≤ t → t ≤ 2 → ∀ y : ℝ, ∀ N : ℕ, 3 ≤ N →
      ∀ {E : Type} [MeasurableSpace E] [StandardBorelSpace E]
        {ρ : Measure E} [IsProbabilityMeasure ρ] {f : Reader E} {record : Ω → E},
        Measurable f → MeasurePreserving record P ρ →
        (∀ᵐ w ∂P, ∀ t, readState f p.2 t (record w) = X t w) →
        (∀ᵐ w ∂P, ∀ t, readState f p.1 t (record w) = Y t w) →
        let k := powerIndex α γ
        (∫ z in highEvent N C₃ (gridU f p t y k),
          payoff (Metric.ball y (r N)) (terminalScale (k+1/2) N)
            (readState f p.1 t z) ∂rootBias ρ f p t M) ≤
          K*2^N*Real.exp (-B*((N:ℝ)/8-1)) := by
  obtain ⟨C₃,K,hC,hK,H⟩ := Unified.AncestorGridTail.weighted_heights a hB
  refine ⟨C₃,K,hC,hK,?_⟩
  intro Ω m P pr F cp rc d b M hM π₀ hπ p hpInit X Y u v hX hY t ht ht' y N hN E mE sb ρ prρ f record hf hm hx hy k
  have ho : p.1.toMeasure ≤ p.2.toMeasure := by
    rw [hpInit]
    exact Measure.le_add_right le_rfl
  have hord := Strong.pathwise_order (d:=d) (b:=b) hY hX ho
  have hmap := physical_bias_map hm hf p hx hy hord t M
  let V := gridU f p t y k
  let g := fun z => payoff (Metric.ball y (r N)) (terminalScale (k+1/2) N)
    (readState f p.1 t z)
  have hV (i : ℕ) (_ : 3 ≤ i) (_ : i ≤ N) : Measurable (V i) :=
    Unified.Laplace30.heatLevel_meas (readState_meas hf p.1 _) (hp i) k y
  have hg : Measurable g := (payoff_meas measurableSet_ball _).comp (readState_meas hf p.1 t)
  have hVe (i : ℕ) (_ : 3 ≤ i) (_ : i ≤ N) :
      ∀ᵐ w ∂P, V i (record w) = Unified.AncestorGridTail.U Y t y k i w := by
    filter_upwards [hy] with w hw
    dsimp [V,gridU,Unified.AncestorGridTail.U,Unified.AncestorGridTail.cut]
    rw [lag_coe,lag_eq,hw]
  have hge : ∀ᵐ w ∂P, g (record w) = Unified.AncestorGridTail.W Y t y k N w := by
    filter_upwards [hy] with w hw
    dsimp [g]
    rw [hw,Unified.AncestorGridTail.W_ball,lag_coe]
    unfold payoff terminalScale r
    rw [neg_div]
  exact H (d:=d) (b:=b) (lo:=p.1) (hi:=p.2) hM π₀ hpInit hX hY t ht ht' y N hN
    hmap hV hg hVe hge

#print axioms lag_coe
#print axioms lag_eq
#print axioms high_actual
end Unified.Local16.Ancestor14
