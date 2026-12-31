import L08Compact.SignedWhiteMass14
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.MeasureTheory.VectorMeasure.Operations
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Unified.Theory15.AfterCut BoundedContinuousFunction
namespace DotCMCompact.SignedMild
open Unified Unified.Gaussian Unified.Mild Unified.Stable Unified.Tail Unified.Theory15.AfterCut

def signedDiff (μ ν : FiniteMeasure ℝ) : SignedMeasure ℝ :=
  μ.toMeasure.toSignedMeasure - ν.toMeasure.toSignedMeasure

/-- Read the literal equality of finite signed measure with a signed Lebesgue
density. No positivity condition on this density is required. -/
theorem signed_density_pair (μ ν : FiniteMeasure ℝ) {d : ℝ → ℝ}
    (hd : Integrable d volume) (he : signedDiff μ ν = volume.withDensityᵥ d)
    (f : ℝ →ᵇ ℝ) :
    pair μ f - pair ν f = ∫ y, f y * d y := by
  let dp := fun y => ENNReal.ofReal (d y)
  let dn := fun y => ENNReal.ofReal (-d y)
  let fp := fun y => (dp y).toReal
  let fn := fun y => (dn y).toReal
  have ip : Integrable fp volume := by simpa only [fp,dp,ENNReal.toReal_ofReal'] using hd.pos_part
  have ineg : Integrable fn volume := by simpa only [fn,dn,ENNReal.toReal_ofReal',Pi.neg_apply] using hd.neg.pos_part
  have hmp : AEMeasurable dp volume := hd.aemeasurable.ennreal_ofReal
  have hmn : AEMeasurable dn volume := hd.aemeasurable.neg.ennreal_ofReal
  have hp : (∫⁻ y, dp y) ≠ ∞ := by
    apply (integrable_toReal_iff hmp (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)).mp
    exact ip
  have hn : (∫⁻ y, dn y) ≠ ∞ := by
    apply (integrable_toReal_iff hmn (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)).mp
    exact ineg
  let mp := volume.withDensity dp
  let mn := volume.withDensity dn
  letI : IsFiniteMeasure mp := isFiniteMeasure_withDensity hp
  letI : IsFiniteMeasure mn := isFiniteMeasure_withDensity hn
  have hdiff : (fun y => fp y - fn y) = d := by
    ext y
    simp only [fp,fn,dp,dn,ENNReal.toReal_ofReal']
    rcases le_or_gt 0 (d y) with hy|hy
    · simp [max_eq_left hy,max_eq_right (neg_nonpos.mpr hy)]
    · simp [max_eq_right hy.le,max_eq_left (neg_nonneg.mpr hy.le)]
  have hs : volume.withDensityᵥ d = mp.toSignedMeasure - mn.toSignedMeasure := by
    rw [← hdiff,withDensityᵥ_sub' ip ineg,withDensityᵥ_toReal hmp hp,withDensityᵥ_toReal hmn hn]
  have hadd : μ.toMeasure + mn = ν.toMeasure + mp := by
    apply Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp
    rw [Measure.toSignedMeasure_add,Measure.toSignedMeasure_add]
    have h := he.trans hs
    unfold signedDiff at h
    calc
      _ = (μ.toMeasure.toSignedMeasure - ν.toMeasure.toSignedMeasure) +
          (ν.toMeasure.toSignedMeasure + mn.toSignedMeasure) := by abel
      _ = (mp.toSignedMeasure - mn.toSignedMeasure) +
          (ν.toMeasure.toSignedMeasure + mn.toSignedMeasure) := by rw [h]
      _ = _ := by abel
  have hint (ρ : Measure ℝ) [IsFiniteMeasure ρ] : Integrable f ρ :=
    (integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable (ae_of_all _ f.norm_coe_le_norm)
  have hI : (∫ y, f y ∂μ.toMeasure) + (∫ y, f y ∂mn) =
      (∫ y, f y ∂ν.toMeasure) + (∫ y, f y ∂mp) := by
    rw [← integral_add_measure (hint μ.toMeasure) (hint mn),hadd,
      integral_add_measure (hint ν.toMeasure) (hint mp)]
  have hIp : (∫ y, f y ∂mp) = ∫ y, fp y * f y :=
    integral_withDensity_eq_integral_toReal_smul₀ hmp (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f
  have hIn : (∫ y, f y ∂mn) = ∫ y, fn y * f y :=
    integral_withDensity_eq_integral_toReal_smul₀ hmn (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f
  have hfp : Integrable (fun y => fp y * f y) := ip.mul_bdd f.continuous.aestronglyMeasurable
    (ae_of_all _ f.norm_coe_le_norm)
  have hfn : Integrable (fun y => fn y * f y) := ineg.mul_bdd f.continuous.aestronglyMeasurable
    (ae_of_all _ f.norm_coe_le_norm)
  unfold pair
  rw [hIp,hIn] at hI
  calc
    _ = (∫ y, fp y * f y) - (∫ y, fn y * f y) := by linarith
    _ = ∫ y, (fp y * f y - fn y * f y) := (integral_sub hfp hfn).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [← sub_mul,congrFun hdiff y,mul_comm]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {α : Stable.Index} {D : MarkedPRM α P F}
    {a d : ℝ≥0 → Ω → ℝ → ℝ} {X Y : Paths.Process Ω}
    {S : Ω → FiniteMeasure (ℝ≥0 × ℝ)}

def ExactLeftDensity (P : Measure Ω) (X Y : Paths.Process Ω)
    (d : ℝ≥0 → Ω → ℝ → ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 1),
      Integrable (d s.toNNReal ω) volume ∧
      signedDiff ((fun t => X t ω).leftLim s.toNNReal) ((fun t => Y t ω).leftLim s.toNNReal) =
        volume.withDensityᵥ (d s.toNNReal ω)

theorem ExactLeftDensity.read (hd : ExactLeftDensity P X Y d) : LeftDensity P X Y d := by
  filter_upwards [hd] with ω hw
  filter_upwards [hw] with s hs
  exact fun f => signed_density_pair _ _ hs.1 hs.2 f

/-- A finite random source measure is measurable by its values on Borel sets. -/
def SourceMeas (S : Ω → FiniteMeasure (ℝ≥0 × ℝ)) : Prop :=
  ∀ A : Set (ℝ≥0 × ℝ), MeasurableSet A → Measurable (fun ω => (S ω).toMeasure A)

theorem SourceMeas.measure (h : SourceMeas S) : Measurable (fun ω => (S ω).toMeasure) :=
  Measure.measurable_of_measurable_coe _ h

/-- The source accumulated up to every time is adapted on the original
filtration, with no future information. -/
def AdaptedSource (F : Filtration ℝ≥0 m) (S : Ω → FiniteMeasure (ℝ≥0 × ℝ)) : Prop :=
  ∀ t : ℝ≥0, ∀ A : Set (ℝ≥0 × ℝ), MeasurableSet A →
    Measurable[F t] (fun ω => (S ω).toMeasure (A ∩ Prod.fst ⁻¹' Ioc (0:ℝ≥0) t))

theorem signedDiff_zero {μ ν : FiniteMeasure ℝ} (h : signedDiff μ ν = 0) : μ = ν :=
  FiniteMeasure.toMeasure_injective
    (Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp (sub_eq_zero.mp h))

theorem exact_signed_stable
    (_hX : Adapted F X) (_hY : Adapted F Y) (_pd : Tail.Pred F d)
    (_hSAdapted : AdaptedSource F S)
    (p : Tail.Pred F a) (hf : ∀ᵐ ω ∂P, Tail.clock α.val 0 1 a ω ≠ ∞)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hc' : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω))
    (hi : ∀ᵐ ω ∂P, signedDiff (X 0 ω) (Y 0 ω) = 0)
    (hd : ExactLeftDensity P X Y d)
    (hm : ∀ᵐ ω ∂P, MemLp (realD d ω) 2 (slab 0 1))
    (hS : ∀ᵐ ω ∂P, ∀ᵐ q ∂(S ω).toMeasure, q.1 ∈ Ioc (0:ℝ≥0) 1)
    (hSm : SourceMeas S) (hw : WeakSigned D a X Y S) :
    ∃ K M, Compensated D (testedMark a (fun _ => 1)) K ∧
      Tail.Jump (basis 0 1) D (DotCMCompact.SignedSource.noiseInput a) 0 1 univ M ∧
      ∀ᵐ ω ∂P, (∀ t ≤ (1:ℝ≥0), pair (X t ω) (fun _ => 1) - pair (Y t ω) (fun _ => 1) =
        K t ω + sourceTest S (block 0 t (fun _ => 1)) ω) ∧
      ∃ h : MemLp (realD d ω) 2 (slab 0 1),
        h.toLp (realD d ω) = M 1 ω + DotCMCompact.SignedSource.sourceTerm (S ω) := by
  obtain ⟨J,hop,hread⟩ := stable_operator p hf hSm.measure hc hc' hw
  obtain ⟨M,hM,hME⟩ := stable_mild p hf hc hc' (hi.mono fun _ h => signedDiff_zero h) hd.read hm
    (hS.mono fun _ h => h.mono fun _ hq => hq.1) hop hread
  obtain ⟨K,hK,hKmass⟩ := stable_mass p hf hc hc' hw
  exact ⟨K,M,hK,hM,hKmass.and hME⟩

theorem exact_signed_white
    (_hX : Adapted F X) (_hY : Adapted F Y) (_pd : Tail.Pred F d)
    (_hSAdapted : AdaptedSource F S)
    (p : Tail.Pred F a) (hf : ∀ᵐ ω ∂P, Tail.clock 2 0 1 a ω ≠ ∞)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hc' : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω))
    (hi : ∀ᵐ ω ∂P, signedDiff (X 0 ω) (Y 0 ω) = 0)
    (hd : ExactLeftDensity P X Y d)
    (hm : ∀ᵐ ω ∂P, MemLp (realD d ω) 2 (slab 0 1))
    (hS : ∀ᵐ ω ∂P, ∀ᵐ q ∂(S ω).toMeasure, q.1 ∈ Ioc (0:ℝ≥0) 1)
    (hSm : SourceMeas S)
    (hw : WeakWhiteSigned (white_window W p hf) X Y S) :
    ∃ M, Tail.Walsh W (basis 0 1) (DotCMCompact.SignedSource.input_pred p)
      (DotCMCompact.SignedSource.input_finite 2 (by norm_num) hf) M ∧
      ∀ᵐ ω ∂P, (∀ t ≤ (1:ℝ≥0), pair (X t ω) (fun _ => 1) - pair (Y t ω) (fun _ => 1) =
        (white_window W p hf).noise t (fun _ => 1) ω + sourceTest S (block 0 t (fun _ => 1)) ω) ∧
      ∃ h : MemLp (realD d ω) 2 (slab 0 1),
        h.toLp (realD d ω) = M 1 ω + DotCMCompact.SignedSource.sourceTerm (S ω) := by
  obtain ⟨M,hM,hME⟩ := white_mild p hf hc hc' (hi.mono fun _ h => signedDiff_zero h) hd.read hm
    (hS.mono fun _ h => h.mono fun _ hq => hq.1) hSm.measure hw
  exact ⟨M,hM,(white_mass (white_window W p hf) hc hc' hw).and hME⟩

end DotCMCompact.SignedMild
#print axioms DotCMCompact.SignedMild.signed_density_pair
#print axioms DotCMCompact.SignedMild.exact_signed_stable
#print axioms DotCMCompact.SignedMild.exact_signed_white
