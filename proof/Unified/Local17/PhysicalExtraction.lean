import Unified.Local17.BoxSequence
import Unified.Local17.PhysicalMoment
import Unified.Local17.VagueTests

/-! A physical unitQ eigenfunction from the positive resolvent. No
preselected series, normalizing factors, extensions or limits are supplied. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

def normalized (P : Kernel State State) (l : ℝ) := normalize (height P l) (resolvent P J l)

def discreteLimit (K : Law) (k b r θ : ℝ) (F : State → ℝ) : Prop :=
  let P := transition K k b
  (∃ l : ℕ → ℝ, (∀ n, r < l n) ∧ Tendsto l atTop (𝓝 r) ∧
    Tendsto (height P ∘ l) atTop atTop ∧ WeightedLimit V (normalized P ∘ l) F) ∧
  Measurable F ∧ HasWeightedNorm V F 1 ∧
  (∃ S : ℝ, 0 ≤ S ∧ Osc (modulus Y cost θ) F S) ∧
  RelativeDecay Y Z (fun _ : Unit => F) ∧
  (∀ μ, 0 ≤ F μ ∧ F μ ≤ V μ ∧ Integrable F (P μ) ∧ act P F μ = r * F μ) ∧
  Measurable (restoreZero 0 F) ∧ restoreZero 0 F 0 = 0 ∧
  ∀ ν, readQ K focus k b (restoreZero 0 F) ν = r * restoreZero 0 F ν

variable {K : Law} {k b r q θ M : ℝ}

theorem physical_extraction (hb : b ∈ Ioo (0:ℝ) 1) (law : ∀ μ, heatRead K b μ)
    (ht : θ ∈ Ioo (0:ℝ) 1) (hm : 0 < M) (hq : 0 ≤ q) (hr : q < r)
    (rad : radiusLimit (transition K k b) r)
    (off : ∀ μ ∉ box Y Z M, act (transition K k b) V μ ≤ q * V μ)
    (aux : ∀ u ∈ ({1/8, 3/8} : Set ℝ), ∀ μ ∉ box Y Z M,
      act (transition K k b) (auxWeight Y Z u) μ ≤ q * auxWeight Y Z u μ)
    (sm : Smoothing (transition K k b) V (modulus Y cost θ))
    (vague : testSmoothing (transition K k b) θ) :
    ∃ F, discreteLimit K k b r θ F := by
  let P := transition K k b
  have rp := hq.trans_lt hr
  have cp := mul_pos (Real.rpow_pos_of_pos hb.1 (-k)) (price_pos hb.1)
  obtain ⟨sub,iy,mean⟩ := act_bound hb law k
  obtain ⟨l,tl,td,hs⟩ := box_sequence sub iy hm hq cp (exponent_mem hb) mean off rad hr
  let f := normalized P ∘ l
  have hv : ∀ μ, 0 < V μ := weight_pos yp zn (1/4) 8
  have iv : ∀ μ, Integrable V (P μ) := integrable_weight my mz yp zn sub iy
    (p := 1/4) (by constructor <;> norm_num) 8
  have mj : Measurable J := measurable_probe mz
  have hj (μ) : 0 ≤ J μ := (probe_bounds (zn μ)).1
  have ij := probe_iterable mz zn sub
  have hl (n) := (hs n).1
  have hd (n) := (hs n).2.1
  have hn (n) := (hs n).2.2.1
  have seq (n) := (hs n).2.2.2
  have pt (n) := (seq n).pointwise hv
  have dp (n) := zero_lt_one.trans_le (hd n)
  have mf (n) : Measurable (f n) :=
    (measurable_of_tendsto_metrizable (fun i => measurable_sums mj i)
      (tendsto_pi_nhds.mpr (pt n))).div_const _
  have bd (n μ) : |f n μ| ≤ V μ := by
    have u := ((hn n).normalize_one (dp n)).bound hv μ
    rw [one_mul] at u
    exact u
  obtain ⟨⟨S,s0,bounds⟩,tails⟩ := normalized_resolvent_bounds my mz yp zp narrow_le ht
    cost_nonneg cost_controls sub hq hr hm sm aux cp (exponent_mem hb) iy mean hs
  have recn (n μ) : f n μ = J μ / height P (l n) + (l n)⁻¹ * act P (f n) μ :=
    normalized_recursion mj hj hv iv ij (rp.trans (hl n)) (dp n) (hn n) (pt n) μ
  have cov := resolvent_cover vague mf (fun i => (bounds i).2) rp hl hd recn
  have nn (n μ) : 0 ≤ f n μ := by
    obtain ⟨lo,le,_⟩ := normalized_bounds hv hj (rp.trans (hl n)) (dp n) (hn n) (pt n) 0 μ
    exact lo.trans le
  have ta : RelativeDecay Y Z (fun n μ => |f n μ|) := by
    simp_rw [abs_of_nonneg (nn _ _)]
    exact tails
  obtain ⟨φ,F,hφ,t⟩ := finite_extraction bd cov ta
  have pl := t.pointwise hv
  have tailφ : RelativeDecay Y Z (f ∘ φ) := by
    intro ε he
    filter_upwards [tails ε he] with L e
    exact fun i => e (φ i)
  obtain ⟨meas,one,eig⟩ := extracted_resolvent_eigen (l := l ∘ φ)
    (D := height P ∘ l ∘ φ) (h := resolvent P J ∘ l ∘ φ) hv iv mj hj ij rp
    (fun i => hl (φ i)) (fun i => hd (φ i)) (tl.comp hφ.tendsto_atTop)
    (td.comp hφ.tendsto_atTop) (fun i => hn (φ i)) (fun i => seq (φ i)) t
  exact ⟨F, ⟨l ∘ φ, fun i => hl (φ i), tl.comp hφ.tendsto_atTop, td.comp hφ.tendsto_atTop, t⟩,
    meas,one,⟨S,s0,osc_limit pl (fun i => (bounds (φ i)).1)⟩,decay_limit tailφ pl,eig,
    restore_meas meas,restoreZero_zero F,unit_eigen hb.1 (law 0) meas (fun μ => (eig μ).2.2.2)⟩

end Unified.Local17.Physical
