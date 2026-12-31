import DS5GateGrid09
import DS5InputDensity

/-! Transport both exact sums through the actual time-space label bijection.
    The weights have their original reading time throughout. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Unified SheTheorem
open SHEUnified.PairFive (labels finite_labels distance)
open SHEUnified.PairFive.Repair
open RectangleScreen (Label t x)
open DS5.Gate09 (label cellEquiv labels_bijective)
open DS5.Grid
open scoped NNReal ENNReal
namespace DS5.RealRows
set_option maxHeartbeats 2500000
universe u w
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {k q h β H K A D c C a : ℝ}
  {hq : 2 < q} {hk : 0 < K} {z : Stage.{u,w} q H a β K A D hq hk}

def byLabel (hh : 0 < h) (v : Label h → Ω → ℝ) : labels h → Ω → ℝ :=
  fun e => v ((cellEquiv hh).symm e)

theorem read_label (hh : 0 < h) (v : Label h → Ω → ℝ) (i : Label h) :
    byLabel hh v (label hh i) = v i := by
  change v ((cellEquiv hh).symm ((cellEquiv hh) i)) = v i
  rw [Equiv.symm_apply_apply]

theorem byLabel_meas (hh : 0 < h) {v : Label h → Ω → ℝ}
    (hv : ∀ i, Measurable[F (t i-h.toNNReal)] (v i)) (e : labels h) :
    Measurable[F (e.val.1.toNNReal-h.toNNReal)] (byLabel hh v e) := by
  obtain ⟨i,rfl⟩ := (labels_bijective hh).2 e
  rw [read_label]
  change Measurable[F ((t i:ℝ).toNNReal-h.toNNReal)] (v i)
  rw [Real.toNNReal_coe]
  exact hv i

theorem byLabel_pack (hh : 0 < h) {v : Label h → Ω → ℝ}
    (ball : ∀ ω i R, Real.sqrt h ≤ R → R ≤ 2 →
      ∑ j ∈ Finset.univ.filter (fun j => RectangleScreen.d t x i j ≤ R), v j ω ≤ C*R^β) :
    letI : Fintype (labels h) := (finite_labels hh).fintype
    ∀ ω e R, Real.sqrt h ≤ R → R ≤ 2 →
      (∑ j, if distance (fun i : labels h => i.val.1) (fun i => i.val.2) e j ≤ R
        then byLabel hh v j ω else 0) ≤ C*R^β := by
  letI : Fintype (labels h) := (finite_labels hh).fintype
  intro ω e R hlo hhi
  obtain ⟨i,rfl⟩ := (labels_bijective hh).2 e
  have h := ball ω i R hlo hhi
  rw [Finset.sum_filter] at h
  refine le_trans (le_of_eq (Fintype.sum_equiv (cellEquiv hh).symm _ _ ?_)) h
  intro j
  obtain ⟨r,rfl⟩ := (cellEquiv hh).surjective j
  rw [Equiv.symm_apply_apply]
  change (if RectangleScreen.d t x i r ≤ R then byLabel hh v (label hh r) ω else 0) =
    (if RectangleScreen.d t x i r ≤ R then v r ω else 0)
  rw [read_label]

theorem sum_original (v : Label z.h → z.Ω → ℝ)
    (mean : letI := z.m; c ≤ ∫ w, ∑ i, v i w ∂z.P)
    (matchW : letI := z.m; ∀ i, (z.d true (label z.hh i)).w =ᵐ[z.P] v i) :
    letI := z.m
    letI : Fintype (labels z.h) := (finite_labels z.hh).fintype
    c ≤ ∫ w, ∑ i, (z.d true i).w w ∂z.P := by
  letI := z.m
  letI : Fintype (labels z.h) := (finite_labels z.hh).fintype
  refine mean.trans_eq (integral_congr_ae ?_)
  filter_upwards [ae_all_iff.mpr matchW] with w hw
  exact Fintype.sum_equiv (cellEquiv z.hh) _ _ (fun i => (hw i).symm)

theorem rectangle_original {T : labels z.h → z.Ω → z.Ω} {L : ℝ≥0}
    (v : Label z.h → z.Ω → ℝ)
    (mean : letI := z.m; c ≤ ∫ w, ∑ i, v i w ∂z.P)
    (matchW : letI := z.m; ∀ i, (z.d true (label z.hh i)).w =ᵐ[z.P] v i)
    (tests : letI := z.m; letI := z.pr;
      ∀ i, let p := z.d true i
        TestDensity z.P p.cut (T i) L ∧ (z.d false i).w =ᵐ[z.P] p.w ∧
          (∀ᵐ w ∂z.P.restrict p.cut, p.w (T i w) = p.w w)) :
    Rectangle z T L c :=
  ⟨tests,sum_original v mean matchW⟩

#print axioms read_label
#print axioms byLabel_meas
#print axioms byLabel_pack
#print axioms sum_original
#print axioms rectangle_original
end DS5.RealRows
