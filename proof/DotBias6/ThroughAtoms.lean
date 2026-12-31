import DotBias6.PinAt
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open Unified Unified.Stable Unified.Stable.Laplace Unified.Local16 Unified.Couple Unified.BridgeScale
open SHEClosed.Actual.Tight.Series (MarkedPath)
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {u v : Paths.Field Ω} {X Y : Paths.Process Ω} {μ ν : FiniteMeasure ℝ}
  {A : Set ℝ} {ξ γ d : ℝ} [F.IsComplete P] [F.IsRightContinuous]


variable {Z : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

theorem atoms_through (D : MarkedPRM a P F)
    (hx : Paths.WeakData P F a.val μ X u) (hy : Paths.WeakData P F a.val ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t ≤ T, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ)) :
    ∀ᵐ ω ∂P, ∀ p, D.N ω {p} ≠ 0 → 0 < p.1 → p.1 ≤ T →
      observed v (ω,p) ≤ observed u (ω,p) := by
  have hu := observed_pred hx.predictable
  have hv := observed_pred hy.predictable
  let E := {z : Ω × Point | (0 < z.2.1 ∧ z.2.1 ≤ T) ∧ observed u z < observed v z}
  have hs : IsStoppingTime F (fun _ => (T:WithTop ℝ≥0)) := isStoppingTime_const _ _
  have hp : MarkedPredictable F (E.indicator (fun _ => (1:ℝ))) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have ht : MeasurableSet {p : ℝ≥0 × Ω | 0 < p.1 ∧ p.1 ≤ T} := by
      simpa only [WithTop.coe_le_coe] using SheTheorem.predictable_stochasticInterval hs
    have hm := measurableSet_lt (show Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ =>
      observed u (p.1.2,p.1.1,p.2)) from hu) hv
    unfold MarkedPredictable
    convert (measurable_const (a := (1:ℝ))).indicator ((measurable_fst ht).inter hm) using 1
    funext p
    simp only [E, Set.indicator, mem_ofPred_eq,mem_inter_iff,mem_preimage]
  have mp : Measurable (fun z : Ω × Point => z.2.1) := measurable_snd.fst
  have hm : MeasurableSet E :=
    ((measurableSet_lt (measurable_const (a := (0:ℝ≥0))) mp).inter
      (measurableSet_le mp (measurable_const (a := T)))).inter
      (measurableSet_lt hu.measurable hv.measurable)
  have he : ∀ᵐ z ∂P.prod (intensity a), z ∉ E := by
    apply (Measure.ae_prod_iff_ae_ae hm.compl).mpr
    filter_upwards [current_through hx hy ho] with ω hw
    apply (Measure.ae_prod_iff_ae_ae (measurable_prodMk_left hm.compl)).mpr
    filter_upwards [nnreal_time (R := fun s => s ≤ T → ∀ᵐ y ∂volume, v s ω y ≤ u s ω y) hw] with s hx'
    by_cases h : s ≤ T
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hx' h)] with p hp'
      exact fun h' => (NNReal.coe_le_coe.mpr hp').not_gt h'.2
    · exact ae_of_all _ fun p h' => h h'.1.2
  have hz := measure_eq_zero_iff_ae_notMem.mpr he
  exact (null_at_atoms D hp hz).mono fun _ h p hp' ht ht' =>
    le_of_not_gt fun h' => h p hp' ⟨⟨ht,ht'⟩,h'⟩

theorem relative_jumps_through (hξ : 0 < ξ) (hγ : 1 / a.val ≤ γ ∧ γ < 1)
    (hx : L28Jump D (shifted A ξ γ) μ X u) (hy : L28Jump D (shifted A ξ γ) ν Y v)
    (ho : ∀ᵐ ω ∂P, ∀ t ≤ T, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ)) (d : ℝ) :
    ∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 → 0 < p.1 → p.1 ≤ T →
      0 < Function.leftLim (massDifference X Y ω) p.1 →
      ratio X Y d p.1 ω = Function.leftLim (fun t => ratio X Y d t ω) p.1 *
        (1 + p.2.2 * relative A ξ γ X Y u v ω p.1 p.2.1) := by
  have hγ0 := (one_div_pos.mpr (zero_lt_one.trans a.property.1)).le.trans hγ.1
  filter_upwards [hx.paths.cadlag,hy.paths.cadlag,mass_jumps_l28 hx,mass_jumps_l28 hy,
    atoms_through D hx.paths hy.paths ho,ratio_paths_l28 hx hy 1] with ω hX hY h₁ h₂ hu hc
  have hk : IsCadlag (massDifference X Y ω) := by simpa only [ratio,div_one] using hc
  intro p hp ht hT hpos
  have hj : massDifference X Y ω p.1 - Function.leftLim (massDifference X Y ω) p.1 =
      p.2.2 * regularGap A ξ γ u v ω p.1 p.2.1 := by
    rw [massDifference_jump hX hY ht,h₁.1 p hp ht,h₂.1 p hp ht,regularGap,mul_sub]
  have : (𝓝[<] p.1).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  have he := leftLim_eq_of_tendsto (f := fun t => ratio X Y d t ω)
    ((hk.tendsto_nhdsLT_leftLim p.1).div_const d)
  have hg := (regular_gap_bounds (A := A) (u := u) (v := v) (ω := ω) (s := p.1)
    (y := p.2.1) hξ hγ0 hγ.2.le (hu p hp ht hT)).1
  have hl := upperLeft_eq (Z := fun t w => massDifference X Y w t) (ω := ω) hk ht
  rw [he,relative,max_eq_left hg,hl,ENNReal.toReal_ofReal hpos.le,ratio,
    sub_eq_iff_eq_add.mp hj]
  have alg (b z k : ℝ) (hb : 0 < b) :
      (z * k + b) / d = b / d * (1 + z * (k / b)) := by
    rw [div_eq_mul_inv _ d,div_eq_mul_inv _ d]
    field_simp
    ring
  exact alg _ _ _ hpos

#print axioms atoms_through
#print axioms relative_jumps_through
end DotBias6
