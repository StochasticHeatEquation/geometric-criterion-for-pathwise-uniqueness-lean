import Unified.VisitPair.Actual
import Unified.VisitPair.UnitBridge

/- The ordinary estimate in sampling units and the assumed maximal tail
are the only asymptotic inputs.  Both actual reader families are obtained
from strong-regularization on the original physical space. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.VisitPair
open Local16 Local18.Focus
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw)

universe w
variable {α γ h u k H C₂ C c e : ℝ}

/-- The maximal tail as an extended-real supremum, with both temporal
endpoints retained. This event equality holds even on exceptional paths. -/
theorem exceed_eq_sup {Ω : Type w} (X Y : Paths.Process Ω) (δ : ℝ) :
    exceed X Y δ = {ω | (δ : EReal) <
      ⨆ s : Iic (2:ℝ≥0), (M X Y s.val ω : EReal)} := by
  ext ω
  change (∃ v : ℝ≥0, v ≤ 2 ∧ δ < M X Y v ω) ↔
    (δ : EReal) < ⨆ s : Iic (2:ℝ≥0), (M X Y s.val ω : EReal)
  rw [lt_iSup_iff]
  constructor
  · rintro ⟨v,hv,hd⟩
    exact ⟨⟨v,hv⟩,EReal.coe_lt_coe_iff.mpr hd⟩
  · rintro ⟨v,hv⟩
    exact ⟨v.val,v.property,EReal.coe_lt_coe_iff.mp hv⟩

section
variable {Ω : Type w} [ms : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 ms} [F.IsComplete P] [F.IsRightContinuous]
    {d : ClockRoot.Driver P F α} {b : Strong.Fixed α}
    {X Y : Paths.Process Ω} {v v' : Paths.Field Ω} {μ ν : State}

/-- The manuscript's ordinary hypothesis expressed on the time-u path,
centered at x and measured in the units (u, sqrt u, u^(k+1/2)).
It uses deterministic starts and does not involve the biased law. -/
def OrdinaryInUnits (d : ClockRoot.Driver P F α) (b : Strong.Fixed α)
    (γ u k H C₂ C c e : ℝ) : Prop :=
  ∀ x ∈ centers, ∀ μ ν : State, heat (2*H+4) 0 (focus u k x μ) ≤ C₂ →
    supported (focus u k x ν) → total (focus u k x ν) ≤ 1 →
    ∀ (X Y : Paths.Process Ω) (v v' : Paths.Field Ω),
      SchemePath d b.scheme γ (μ+ν) X v → SchemePath d b.scheme γ μ Y v' →
      c*total (focus u k x ν) - e ≤ ∫ ω,
        income unit (heat H 0) C c 1 (focus u k x (X u.toNNReal ω))
          (focus u k x (Y u.toNNReal ω)) ∂P

theorem units_on_record {D : Type*} [MeasurableSpace D] {ρ : Measure D}
    {T : Ω → D} {f : State × D → State} (hp : MeasurePreserving T P ρ)
    (mf : Measurable f)
    (solve : ∀ μ, ∃ X v, SchemePath d b.scheme γ μ X v ∧
      ∀ ω, X u.toNNReal ω = f (μ,T ω))
    (ord : OrdinaryInUnits d b γ u k H C₂ C c e) :
    ∀ x ∈ centers, UnitFirst ρ f u k x H C₂ C c e := by
  intro x hx μ ν hm hs hz
  obtain ⟨U,v,hv,hu⟩ := solve (μ+ν)
  obtain ⟨V,v',hv',hl⟩ := solve μ
  have a := ord x hx μ ν hm hs hz U V v v' hv hv'
  change c*total (focus u k x ν) - e ≤ ∫ i, unitPay f u k x H C c μ ν i ∂ρ
  rw [← hp.map_eq,integral_map hp.measurable.aemeasurable
    (unitPay_meas mf u k x H C c μ ν).aestronglyMeasurable]
  refine a.trans_eq (integral_congr_ae ?_)
  filter_upwards with ω
  rw [hu,hl]
  rfl

theorem actual_grid (x : SchemePath d b.scheme γ (μ+ν) X v)
    (y : SchemePath d b.scheme γ μ Y v')
    (hz : 0 < total ν) (hu : 0 < u) (uh : u ≤ h) (hh : h ≤ 1)
    (hH : 0 < H) (hc : 0 < c) (he : 0 ≤ e)
    (ord : OrdinaryInUnits d b γ u k H C₂ C c e) :
    gridClaim P X Y (total ν) h u k H C₂ C c e := by
  cases d with
  | white W =>
    change WhitePath W b.scheme γ (μ+ν) X v at x
    have hg : RootAux.Admissible 2 γ := ⟨by norm_num,le_rfl,x.range.1,x.range.2⟩
    obtain ⟨ρ,hρ,K,hK,f,hf,_,hw⟩ := Strong.white_regular_input.{w} b.regular hg
    obtain ⟨hp,hs⟩ := hw W
    apply white_grid (b:=b) x y hf hz hu uh hh hH hc he
    refine units_on_record (d:=.white W) (b:=b) (f:=readAt f u.toNNReal) hp
      ((measurable_pi_apply u.toNNReal).comp hf.measurable.subtypeVal) ?_ ord
    intro σ
    exact ⟨_,_,(hs σ).1,fun _ => rfl⟩
  | @marked δ N =>
    change MarkedPath N b.scheme γ (μ+ν) X v at x
    have hg : RootAux.Admissible δ.val γ :=
      ⟨δ.property.1,δ.property.2.le,x.range.1,x.range.2⟩
    obtain ⟨ρ,hρ,K,hK,f,hf,_,hw⟩ := Strong.marked_regular_input.{w} δ b.regular hg
    obtain ⟨hp,hs⟩ := hw N
    apply marked_grid (b:=b) x y hf hz hu uh hh hH hc he
    refine units_on_record (d:=.marked N) (b:=b) (f:=readAt f u.toNNReal) hp
      ((measurable_pi_apply u.toNNReal).comp hf.measurable.subtypeVal) ?_ ord
    intro σ
    exact ⟨_,_,(hs σ).1,fun _ => rfl⟩

end

section
variable {Ω : ℕ → Type w} [ms : ∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {F : ∀ n, Filtration ℝ≥0 (ms n)} [∀ n, (F n).IsComplete (P n)]
    [∀ n, (F n).IsRightContinuous]
    {d : ∀ n, ClockRoot.Driver (P n) (F n) α} {b : ℕ → Strong.Fixed α}
    {X Y : ∀ n, Paths.Process (Ω n)} {v v' : ∀ n, Paths.Field (Ω n)}
    {μ ν : ℕ → State} {err : ℕ → ℝ}

/-- biased-first-sampling-visit-proof.  The common driver, physical
space and both deterministic starts may vary with the index.
The three constants in order are c/2, c and C. -/
theorem biased_first_sampling_visit
    (x : ∀ n, SchemePath (d n) (b n).scheme γ (μ n+ν n) (X n) (v n))
    (y : ∀ n, SchemePath (d n) (b n).scheme γ (μ n) (Y n) (v' n))
    (hz : ∀ n, 0 < total (ν n)) (hu : 0 < u) (uh : u ≤ h) (hh : h ≤ 1)
    (hH : 32 ≤ H) (hc : 0 < c) (hC : 0 < C)
    (he : ∀ n, 0 ≤ err n)
    (rate : Tendsto (fun n => err n / total (ν n)) atTop (𝓝 0))
    (ord : ∀ᶠ n in atTop, OrdinaryInUnits (d n) (b n) γ u k H C₂ C c (err n))
    (tail : ∀ δ : ℝ, 0 < δ → Tendsto (fun n =>
      (Q (P n) (X n) (Y n) (total (ν n))).real (exceed (X n) (Y n) δ)) atTop (𝓝 0)) :
    0 < c/2 ∧ 0 < c ∧ 0 < C ∧
    ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        c * bracket (fromGrid (P n) (X n) (Y n) (total (ν n)) h u k H C₂) - r n ≤
          bracket (toGrid (P n) (X n) (Y n) (total (ν n)) h u k H C c) := by
  have hw := weight_pos hu k
  refine ⟨half_pos hc,hc,hC,fun n => gridLoss (P n) (X n) (Y n)
    (total (ν n)) u k c (err n),?_,?_,?_⟩
  · intro n
    exact add_nonneg (add_nonneg (mul_nonneg hc.le measureReal_nonneg) measureReal_nonneg)
      (div_nonneg (mul_nonneg hw.le (he n)) (hz n).le)
  · exact loss_rate c (weight u k) rate (tail _ hw) (tail _ (mul_pos (half_pos hc) hw))
  · filter_upwards [ord] with n hn
    exact actual_grid (x n) (y n) (hz n) hu uh hh (by linarith) hc (he n) hn

end
end Unified.VisitPair
