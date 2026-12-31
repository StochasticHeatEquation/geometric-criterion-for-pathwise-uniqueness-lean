import Actual.JointInput
import SchemeChannels

/-! Independent of the optional extension used for arbitrary raw atomic
drivers. For the two ordinary finite schemes, pass from convergence of
the original pair to convergence with the original integral. The weak
equation and any convergence of integrals are absent from the inputs.
The codec and zero extension come from handoff B129g08. -/
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.PathSpace.DotFinite
open Limit Driven Stable SheTheorem Group17.StableArray Group08
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} {F : Filtration ℝ≥0 m} [F.IsComplete P]
    [F.IsRightContinuous] {v : Paths.Field Ω} {α δ : Index} {γ : ℝ} {k : ℕ → ℕ}
    {Z : Ω → Space} {X : ∀ n, Ωn n → Space}

variable {u : ∀ n, Paths.Field (Ωn n)}


section Codec
variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y]
    {Yn : ∀ n, Ωn n → Y} {A : Ω → Y} {Jn : ∀ n, Test → Ωn n → ℝ} {H : ℝ≥0 → Test → Ω → ℝ}

/-- Output on the original countable product Y, not on a grid marginal. -/
def FullLaw (Pn : ∀ n, Measure (Ωn n)) [∀ n, IsProbabilityMeasure (Pn n)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ∀ n, Ωn n → Space) (Z : Ω → Space) (Yn : ∀ n, Ωn n → Y) (A : Ω → Y)
    (Jn : ∀ n, Test → Ωn n → ℝ) (H : ℝ≥0 → Test → Ω → ℝ) :=
  ∀ N : ℕ, 0 < N → ∀ g, Good g → Within N g →
    TendstoInDistribution (fun n ω => ((X n ω,Yn n ω),Jn n g ω)) atTop
      (fun ω => ((Z ω,A ω),H N g ω)) Pn P

theorem encode_law {e : Y → ArrayR} (hc : Continuous e)
    (law : TendstoInDistribution (fun n ω => (X n ω,Yn n ω)) atTop (fun ω => (Z ω,A ω)) Pn P) :
    TendstoInDistribution (fun n ω => (X n ω,e (Yn n ω))) atTop (fun ω => (Z ω,e (A ω))) Pn P :=
  law.continuous_comp ((continuous_id (X := Space)).prodMap hc)

theorem decode_law {e : Y → ArrayR} {d : ArrayR → Y}
    (hc : Continuous d) (hi : Function.LeftInverse d e)
    (law : ApproxLaw Pn P X Z (fun n => e ∘ Yn n) (e ∘ A) Jn H) :
    FullLaw Pn P X Z Yn A Jn H := by
  intro N hN g hg hpg
  have c : Continuous (fun z : (Space × ArrayR) × ℝ => ((z.1.1,d z.1.2),z.2)) :=
    ((continuous_fst.comp continuous_fst).prodMk
      (hc.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd
  refine ((law N hN g hg hpg).continuous_comp c).congr (fun n => ?_) ?_
  · exact ae_of_all _ fun ω => Prod.ext (Prod.ext rfl (hi _)) rfl
  · exact ae_of_all _ fun ω => Prod.ext (Prod.ext rfl (hi _)) rfl

def QT (N : ℕ) : Set (ℝ × ℝ) := Ioo 0 (N:ℝ) ×ˢ univ
def zeroTest {N : ℕ} (g : QT N → ℝ) : Test :=
  fun z => Function.extend (Subtype.val : QT N → ℝ × ℝ) g (fun _ => 0) ((z.1:ℝ),z.2)

theorem zeroTest_inside {N : ℕ} (g : QT N → ℝ) (z : QT N) :
    zeroTest g (z.val.1.toNNReal,z.val.2) = g z := by
  rw [zeroTest,Real.coe_toNNReal _ z.property.1.1.le]
  exact Subtype.val_injective.extend_apply g _ z

theorem zeroTest_outside {N : ℕ} (g : QT N → ℝ) : Within N (zeroTest g) := by
  intro z hz
  apply Function.extend_apply'
  rintro ⟨w,hw⟩
  have h := w.property
  rw [hw] at h
  exact hz (by simpa only [mem_Ioo,← NNReal.coe_lt_coe,NNReal.coe_zero,NNReal.coe_natCast]
    using h.1)

theorem zeroTest_good {N : ℕ} {g : QT N → ℝ} (hm : Measurable g)
    (hb : Bornology.IsBounded (Set.range g)) : Good (zeroTest g) := by
  have hQ : MeasurableSet (QT N) := measurableSet_Ioo.prod MeasurableSet.univ
  obtain ⟨C,hC⟩ := hb.exists_norm_le
  refine ⟨((MeasurableEmbedding.subtypeVal hQ).measurable_extend hm
    (measurable_const (a:=(0:ℝ)))).comp
    ((NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd),
    max C 0,fun z => ?_⟩
  by_cases ht : z.1 ∈ Ioo 0 (N:ℝ≥0)
  · have he : ((z.1:ℝ),z.2) ∈ QT N := by
      exact ⟨by simpa only [mem_Ioo,← NNReal.coe_lt_coe,NNReal.coe_zero,NNReal.coe_natCast]
        using ht,mem_univ _⟩
    let w : QT N := ⟨_,he⟩
    have h : zeroTest g z = g w := Subtype.val_injective.extend_apply g _ w
    rw [h]
    exact (hC _ (mem_range_self w)).trans (le_max_left _ _)
  rw [zeroTest_outside g z ht,norm_zero]
  exact le_max_right _ _


theorem FullLaw.integral_on_Q
    (law : FullLaw Pn P X Z Yn A Jn H)
    {N : ℕ} (hN : 0 < N) (g : QT N → ℝ) (hm : Measurable g)
    (hb : Bornology.IsBounded (Set.range g)) :
    TendstoInDistribution (fun n ω => ((X n ω,Yn n ω),Jn n (zeroTest g) ω)) atTop
      (fun ω => ((Z ω,A ω),H N (zeroTest g) ω)) Pn P :=
  law N hN _ (zeroTest_good hm hb) (zeroTest_outside g)

end Codec

variable [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]

theorem gaussian_on_Q (W : WhiteNoise P F)
    (B : ∀ n, MarkedPRM δ (Pn n) (Fn n))
    (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (b : Scheme 2) (hg : 1 / (2:ℝ) ≤ γ) (hg' : γ < 1)
    (hu : ∀ n, Paths.PredictableField (Fn n).predictable (u n))
    (hx : ∀ n, represents (Pn n) read (X n) (u n))
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    (law : TendstoInDistribution (fun n ω => (X n ω,finiteSheet (B n) (atomic δ (hp n)) ω))
      atTop (fun ω => (Z ω,whiteSheet W ω)) Pn P) :
    ∃ hw : Gaussian.Multiplier W 1 (amplitude b γ v),
      ∀ T : ℕ, 0 < T → ∀ g : QT T → ℝ, Measurable g → Bornology.IsBounded (Set.range g) →
        TendstoInDistribution
          (fun n ω => ((X n ω,finiteSheet (B n) (atomic δ (hp n)) ω),
            pre (B n) (atomic δ (hp n)) b γ (u n) (zeroTest g) ω))
          atTop (fun ω => ((Z ω,whiteSheet W ω),hw.noise T (zeroTest g) ω)) Pn P := by
  have h : Admissible 2 γ := ⟨by norm_num,le_rfl,hg,hg'⟩
  obtain ⟨hw,_⟩ := realized_white W b hg hg' hv (represented_local coords hz hv)
  have hA := gaussian_approx (idx:=gridIndex)
    (Dn:=fun n => packWhite ∘ finiteSheet (B n) (atomic δ (hp n))) (A:=packWhite ∘ whiteSheet W)
    hp hk b h coords hx hu B (fun n => finite_record (B n) _ (fun _ => 0))
    hz hv (white_record_full W) hw (encode_law packWhite_cont law)
  have hf := decode_law (e:=packWhite) (d:=Prod.fst ∘ unpack)
    (Yn:=fun n => finiteSheet (B n) (atomic δ (hp n))) (A:=whiteSheet W)
    (continuous_fst.comp unpack_cont) sheet_unpack hA
  exact ⟨hw,fun _ hT g hm hb => hf.integral_on_Q hT g hm hb⟩

/-- The count channel may either be the original counts or the retained
counts. The stochastic integral always uses the very same restricted measure. -/
theorem stable_on_Q (D : MarkedPRM α P F)
    (B : ∀ n, MarkedPRM α (Pn n) (Fn n)) (C : ∀ n, Ωn n → Counts)
    (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (b : Scheme α.val) (hg : 1 / α.val ≤ γ) (hg' : γ < 1)
    (hu : ∀ n, Paths.PredictableField (Fn n).predictable (u n))
    (hx : ∀ n, represents (Pn n) read (X n) (u n))
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    (law : TendstoInDistribution (fun n ω => (X n ω,(finiteSheet (B n) (truncated α (hp n)) ω,C n ω)))
      atTop (fun ω => (Z ω,fullArray D .all ω)) Pn P) :
    ∃ H : ℝ≥0 → Test → Ω → ℝ,
      (∀ g, Good g → Compensated D (timeMarkField 1 (amplitude b γ v) g)
        (fun t => H t g) ∧ Adapted F (fun t => H t g) ∧ ∀ ω, IsCadlag fun t => H t g ω) ∧
      ∀ T : ℕ, 0 < T → ∀ g : QT T → ℝ, Measurable g → Bornology.IsBounded (Set.range g) →
        TendstoInDistribution
          (fun n ω => ((X n ω,(finiteSheet (B n) (truncated α (hp n)) ω,C n ω)),
            pre (B n) (truncated α (hp n)) b γ (u n) (zeroTest g) ω))
          atTop (fun ω => ((Z ω,fullArray D .all ω),H T (zeroTest g) ω)) Pn P := by
  have h : Admissible α.val γ := ⟨α.property.1,α.property.2.le,hg,hg'⟩
  obtain ⟨I,hi,_⟩ := stable_limit_ramps D b hg hg' hv (represented_local coords hz hv)
  let H := fun t g => I g t
  let A := fun n (ω : Ωn n) => (finiteSheet (B n) (truncated α (hp n)) ω,C n ω)
  have hA := stable_approx (idx:=gridIndex) (Dn:=fun n => pack ∘ A n)
    (A:=pack ∘ fullArray D .all) (H:=H)
    hp hk b h coords hx hu B (fun n => finite_record (B n) _ (C n))
    hz hv (stable_record_full D) (fun g hgood => ⟨(hi g hgood).1,(hi g hgood).2.1⟩)
    (encode_law pack_cont law)
  have hf := decode_law (e:=pack) (d:=unpack) (Yn:=A) (A:=fullArray D .all)
    unpack_cont unpack_pack hA
  exact ⟨H,hi,fun _ hT g hm hb => hf.integral_on_Q hT g hm hb⟩

end SHEClosed.Actual.PathSpace.DotFinite
end
