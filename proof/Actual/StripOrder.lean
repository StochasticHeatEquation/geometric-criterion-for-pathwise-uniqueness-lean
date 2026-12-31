import Actual.SeriesSpace
import Actual.TapeOrder
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight.Series
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace Driven
variable {I : Type} [Countable I]

def Dominated (x y : Space) : Prop := ∀ n, (x.val n).1 ≤ (y.val n).1

theorem dominated_closed : IsClosed {p : Space × Space | Dominated p.1 p.2} := by
  rw [show {p : Space × Space | Dominated p.1 p.2} =
    ⋂ n : ℕ, {p : Space × Space | (p.1.val n).1 ≤ (p.2.val n).1} from by ext; simp [Dominated]]
  exact isClosed_iInter fun n => isClosed_le ((PathSpace.coord_cont n).fst.comp continuous_fst)
    ((PathSpace.coord_cont n).fst.comp continuous_snd)

omit m in
theorem dominated_display {X Y : Ω → Space} {ω : Ω} (h : Dominated (X ω) (Y ω)) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), display X t.toNNReal ω ≤ᵐ[volume] display Y t.toNNReal ω := by
  have he (n : ℕ) : value (slices (display X) ω) ≤ᵐ[Clock.spaceTime n] value (slices (display Y) ω) := by
    filter_upwards [(display_eq X ω n).trans (first (X ω) n).symm,
      (display_eq Y ω n).trans (first (Y ω) n).symm,(Lp.coeFn_le _ _).mpr (h n)] with z hx hy hz
    exact hx.trans_le (hz.trans_eq hy.symm)
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  filter_upwards [ae_all_iff.mpr (fun n : ℕ =>
    (ae_restrict_iff' measurableSet_Ioc).mp (Measure.ae_ae_of_ae_prod (he n)))] with t ht ht'
  obtain ⟨n,hn⟩ := exists_nat_ge t
  filter_upwards [ht n ⟨ht',by simpa using hn⟩] with x hx
  exact NNReal.coe_le_coe.mp hx

variable [IsProbabilityMeasure P] {ν : FiniteMeasure ℝ}

theorem stage_order [F.IsComplete P] (D : MarkedPRM δ P F) (L : Layer δ k) (b : Scheme a)
    (hp : 0 < k) (hg : γ ∈ Icc (0:ℝ) 1) (hm : μ.toMeasure ≤ ν.toMeasure) :
    ∀ᵐ ω ∂P, Dominated (path (stage D L μ b hp hg) ω) (path (stage D L ν b hp hg) ω) := by
  let p := recipe L b hp hg
  have hd : 0 < 1/(k:ℝ) := by positivity
  filter_upwards [sparse_history D L,generated_valid D L p μ hd,generated_valid D L p ν hd]
    with ω hs hu hv
  let u := slices (stage D L μ b hp hg) ω
  let w := slices (stage D L ν b hp hg) ω
  have he : encode u = (⟨embed hu,u,hu,rfl⟩ : Space) := by classical exact dite_eq_left hu
  have he' : encode w = (⟨embed hv,w,hv,rfl⟩ : Space) := by classical exact dite_eq_left hv
  change Dominated (encode u) (encode w)
  rw [he,he']
  intro n
  apply (Lp.coeFn_le _ _).mp
  have ht : ∀ᵐ z ∂Clock.spaceTime n, z.1 ∈ Ioc (0:ℝ) ((n:ℝ≥0):ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [(hu.one n).coeFn_toLp,(hv.one n).coeFn_toLp,ht] with z hz hz' h
  exact hz.trans_le ((NNReal.coe_mono (Real.toNNReal_mono (field_order p hm hd
    (hs z.1.toNNReal) (NNReal.coe_pos.mpr (Real.toNNReal_pos.mpr h.1)) z.2))).trans_eq hz'.symm)

end SHEClosed.Actual.Tight.Series
