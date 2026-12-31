import Unified.CoupleOrder
import Unified.ConvObservation

/-! No exceptional set is evaluated at a random time. First assemble
countably many finite strips and then use right continuity of both paths. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open scoped NNReal ENNReal
namespace DotCM.Order43

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {u v : Paths.Field Ω} {X Y : Paths.Process Ω}

theorem paths (hx : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hy : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω))
    (hu : Paths.RepresentsLeft P X u) (hv : Paths.RepresentsLeft P Y v)
    (h : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime (n:ℝ≥0),
      u p.1.toNNReal ω p.2 ≤ v p.1.toNNReal ω p.2) :
    ∀ᵐ ω ∂P, ∀ t, (X t ω).toMeasure ≤ (Y t ω).toMeasure := by
  apply Couple.order_of_density hx hy hu hv
  filter_upwards [ae_all_iff.mpr h] with ω hw
  have e (n : ℕ) : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioc (0:ℝ) (n:ℝ) →
      ∀ᵐ y ∂volume, u t.toNNReal ω y ≤ v t.toNNReal ω y := by
    have k := hw n
    unfold Clock.spaceTime at k
    rw [NNReal.coe_natCast] at k
    exact (ae_restrict_iff' measurableSet_Ioc).mp (Measure.ae_ae_of_ae_prod k)
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  filter_upwards [ae_all_iff.mpr e] with t ht hp
  obtain ⟨n,hn⟩ := exists_nat_gt t
  exact ht n ⟨hp,hn.le⟩

theorem selected_paths {A : Set Ω}
    (hx : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) (hy : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω))
    (hu : Paths.RepresentsLeft P X u) (hv : Paths.RepresentsLeft P Y v)
    (h : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime (n:ℝ≥0),
      u p.1.toNNReal ω p.2 ≤ v p.1.toNNReal ω p.2) :
    ∀ᵐ ω ∂P, ω ∈ A → ∀ t, (X t ω).toMeasure ≤ (Y t ω).toMeasure :=
  (paths hx hy hu hv h).mono fun _ k _ => k

/-- An event may be retained, including the useful positive-weight set.
No restriction of the probability space or of either driving noise. -/
def Strips (P : Measure Ω) (A : Set Ω) (u v : Paths.Field Ω) : Prop :=
  ∀ n : ℕ, ∀ᵐ ω ∂P, ω ∈ A → ∀ᵐ p ∂Clock.spaceTime (n:ℝ≥0),
    u p.1.toNNReal ω p.2 ≤ v p.1.toNNReal ω p.2

theorem event_paths {A : Set Ω}
    (hx : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) (hy : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω))
    (hu : Paths.RepresentsLeft P X u) (hv : Paths.RepresentsLeft P Y v)
    (h : Strips P A u v) :
    ∀ᵐ ω ∂P, ω ∈ A → ∀ t, (X t ω).toMeasure ≤ (Y t ω).toMeasure := by
  filter_upwards [ae_all_iff.mpr (show ∀ n : ℕ, ∀ᵐ ω ∂P, ω ∈ A →
      ∀ᵐ p ∂Clock.spaceTime (n:ℝ≥0), u p.1.toNNReal ω p.2 ≤ v p.1.toNNReal ω p.2 from h),
    hx,hy,Measure.ae_ae_of_ae_prod hu,Measure.ae_ae_of_ae_prod hv] with ω he hc hd huω hvω ha
  apply Couple.order_of_left hc hd
  have e (n : ℕ) : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioc (0:ℝ) (n:ℝ) →
      ∀ᵐ y ∂volume, u t.toNNReal ω y ≤ v t.toNNReal ω y := by
    have k := he n ha
    unfold Clock.spaceTime at k
    rw [NNReal.coe_natCast] at k
    exact (ae_restrict_iff' measurableSet_Ioc).mp (Measure.ae_ae_of_ae_prod k)
  have he' : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ᵐ y ∂volume,
      u t.toNNReal ω y ≤ v t.toNNReal ω y := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards [ae_all_iff.mpr e] with t ht hp
    obtain ⟨n,hn⟩ := exists_nat_gt t
    exact ht n ⟨hp,hn.le⟩
  filter_upwards [huω,hvω,he'] with t h₁ h₂ ht
  rw [h₁,h₂]
  exact withDensity_mono (ht.mono fun _ hy => ENNReal.coe_le_coe.mpr hy)

end DotCM.Order43
