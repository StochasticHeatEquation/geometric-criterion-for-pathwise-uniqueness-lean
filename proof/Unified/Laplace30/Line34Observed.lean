import Unified.Laplace30.Line34Eval

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16 ProbabilityTheory
open scoped NNReal ENNReal Topology Unified.Conv RealInnerProductSpace BoundedContinuousFunction
open Unified.Group16Stop Unified.LinearInputs16
open Unified.Couple.Lip (slice)
open Unified.Stable Unified.Theory10 SHEUnified.TriHeat
open Unified.Theory12 (response response_pred)
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity
open SHEUnified.TriHeat (input)
noncomputable section
namespace Unified.Laplace30.DualOrder.Line34
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {δ : Stable.Index} {D : MarkedPRM δ P F} {γ : ℝ} {b : Local16.Strong.Fixed δ.val}
    {f g : ScalarField Ω} {S R T : ℝ≥0} {η M : ℝ} {ν : FiniteMeasure ℝ}
    {ok : RootAux.Admissible δ.val γ}

open Unified.Theory12 Unified.Theory12.DC30
variable {C : Theory12.DC30.Strip} {A : Set ℝ} {I : ℝ≥0 → Ω → ℝ}

variable {u : Paths.Field Ω} {X : Paths.Process Ω} {k : ℕ}

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem clear_absent (D : MarkedPRM δ P F) (ok : RootAux.Admissible δ.val γ)
    (hC : StripsFor b ok T C) (k : ℕ) :
    ∀ᵐ ω ∂P, ω ∈ clearMarks D C k →
      ω ∈ absent D (upperBand δ T b.interval.measurableSet (b.bounded δ.property.2)
        (by positivity : 0 < (k:ℝ)+1)) := by
  let W := largeWindow δ C.mT C.mB C.fT C.fB k
  filter_upwards [D.version W] with ω hw
  intro h
  have hn : D.N ω W.carrier = 0 := by
    change D.count W ω = 0 at h
    simp [hw,h]
  exact measure_mono_null (show (upperBand δ T b.interval.measurableSet
    (b.bounded δ.property.2) (by positivity : 0 < (k:ℝ)+1)).carrier ⊆ W.carrier from
    fun _ hz => ⟨hC.1.symm ▸ hz.1,hC.2.1 hz.2.1,hz.2.2⟩) hn

theorem read_cap (D : MarkedPRM δ P F) (hA : MeasurableSet A)
    (hb : Bornology.IsBounded A) (hm : 0 < M)
    (hT : C.T = Ioc 0 T) (hB : A ⊆ C.B)
    (p : PredictableField F f) (i : MemLp (plain f) 2 (baseMeasure P))
    (hs : limited T A f) :
    ∀ᵐ ω ∂capMeasure D (upperBand δ T hA hb hm),
      truncatedValue D C hm p i ω =
      capEval D hA hb hm (pred_test p) (square_test T A p i) ω -
        tailDrift δ T A M (vecTest f) ω := by
  let l := (small_local hA hm (pred_test p) (square_test T A p i) δ).some
  have hp := part_pred (T:=T) hA (show MeasurableSet (Ioc 0 M) from measurableSet_Ioc) (pred_test p)
  have hj := (D.integral_spec l.cost_finite hp).compensated hp l.cost_finite
  have hac := Measure.absolutelyContinuous_of_le_smul (cap_le D (upperBand δ T hA hb hm))
  filter_upwards [hac.ae_le (read_sub hA hm hT hB p i hs hj),
    cap_evaluation D hA hb hm (pred_test p) (square_test T A p i) le_rfl hj] with ω he hv
  exact he.symm.trans hv

/-- Full and capped weak readings on the identical input and identical strip. -/
theorem observed (ok : RootAux.Admissible δ.val γ) (ht : 0 < T)
    (x : SchemePath (.marked D) b.scheme γ ν X u)
    (hC : StripsFor b ok T C)
    (hf : Capped D freeHeat T b.A ((k:ℝ)+1) (quot34 b γ f 0) f (sourceHeat Ω ν))
    (i : MemLp (frame T f) 2 (planeNoise P)) (φ : ℝ →ᵇ ℝ) :
    ∀ᵐ ω ∂P, ω ∈ clearMarks D C k →
      observe φ (X T ω) = (∫ y, ∫ z, heatKernel T (z-y) * φ z ∂volume ∂ν) +
        compensated D (show 0 < (k:ℝ)+1 by positivity) (DC30.strip_le C)
          (line_meas T φ) (line_bound T φ) (coef_pred b.interval.convex measurable_id hf.1)
          (coef_mem b.interval.convex b.pos (gamma0 ok) ok.sub.le measurable_id hf.1 i) ω := by
  let hA := b.interval.measurableSet
  let hb := b.bounded δ.property.2
  have hm : 0 < (k:ℝ)+1 := by positivity
  let B := upperBand δ T hA hb hm
  let Q := capMeasure D B
  have hac := Measure.absolutelyContinuous_of_le_smul (cap_le D B)
  have hca : P.restrict (absent D B) ≪ Q :=
    Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr (measure_ne_top P _))
  have hu := physical_full ok x T
  obtain ⟨I,hI,hr⟩ := original_terminal x ht φ
  have hJ := physical_test ok φ hu.1 hI
  have hp := pred_test (tested_pred b γ T φ hu.1)
  have hi := tested_square b ok φ hu.1 hu.2.1
  obtain ⟨p,j,hj⟩ := weight_truncated D C hm (line_meas T φ) (line_bound T φ)
    (coef_pred b.interval.convex measurable_id hf.1)
    (coef_mem b.interval.convex b.pos (gamma0 ok) ok.sub.le measurable_id hf.1 i)
  have he : ∀ᵐ ω ∂Q, vecTest (tested b γ T φ (real34 u)) ω =ᵐ[box T b.A]
      vecTest (tested b γ T φ f) ω := by
    filter_upwards [hac.ae_le (cap_agreement ok hm hf hu),
      cap_absent D hA hb hm (le_refl T) le_rfl] with ω hv hn
    have hl : box T b.A ≤ box T univ := Measure.restrict_mono_set _
      (show Ioc 0 T ×ˢ b.A ⊆ Ioc 0 T ×ˢ (univ : Set ℝ) from fun _ e => ⟨e.1,trivial⟩)
    filter_upwards [(hv hn).filter_mono (ae_mono hl)] with z hz
    simp only [vecTest,tested_value,amp34,response,hz]
  have eq : I T =ᵐ[Q] ⇑(truncatedValue D C hm p j) := by
    filter_upwards [full_switch D hA hb hm hp hi hJ,
      cap_congr D hA hb hm hp hi (pred_test p) (square_test T b.A p j) he,
      read_cap D hA hb hm hC.1 hC.2.1 p j (tested_lim b γ T φ f),he] with ω h1 h2 h3 h4
    rw [h1,h2,h3,tailDrift,tailDrift]
    exact congrArg (fun z : ℝ => _ - _ * z) (integral_congr_ae h4)
  rw [← hj]
  filter_upwards [hr,clear_absent D ok hC k,
    (ae_restrict_iff' (absent_meas D B)).mp (hca.ae_le eq)] with ω hw ha hm'
  intro hc
  exact hw.trans (congrArg (_ + ·) (hm' (ha hc)))

end Unified.Laplace30.DualOrder.Line34
end
