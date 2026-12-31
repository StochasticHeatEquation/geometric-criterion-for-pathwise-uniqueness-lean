import SchemeChannels
import SchemeLaw
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.PathSpace.Group08
open Limit Driven Stable SheTheorem Group17.StableArray

variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} [∀ n, (Fn n).IsComplete (Pn n)]
    [∀ n, (Fn n).IsRightContinuous] {F : Filtration ℝ≥0 m} [F.IsComplete P]
    [F.IsRightContinuous] {v : Paths.Field Ω} {α δ : Index} {γ : ℝ} {k : ℕ → ℕ}
    {Z : Ω → Space} {X : ∀ n, Ωn n → Space}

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
end Codec


/-- The assumption is the subsequential law of the actual fields and
all rational boxes of the atomic approximation. No record hypothesis. -/
theorem gaussian_full (W : WhiteNoise P F)
    (B : ∀ n, MarkedPRM δ (Pn n) (Fn n)) (μ : FiniteMeasure ℝ)
    (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (b : Scheme 2) (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    (law : TendstoInDistribution
      (fun n ω => (path (stage (B n) (atomic δ (hp n)) μ b (hp n) (white_range hg hg')) ω,
        finiteSheet (B n) (atomic δ (hp n)) ω))
      atTop (fun ω => (Z ω,whiteSheet W ω)) Pn P) :
    ∃ hw : Gaussian.Multiplier W 1 (amplitude b γ v),
      FullLaw Pn P
        (fun n => path (stage (B n) (atomic δ (hp n)) μ b (hp n) (white_range hg hg')))
        Z (fun n => finiteSheet (B n) (atomic δ (hp n))) (whiteSheet W)
        (fun n => pre (B n) (atomic δ (hp n)) b γ
          (stage (B n) (atomic δ (hp n)) μ b (hp n) (white_range hg hg'))) hw.noise ∧
      Recovered P F 2 μ v hw.noise := by
  let L := fun n => atomic δ (hp n)
  obtain ⟨hw,hi,hr⟩ := gaussian_arrays (idx := gridIndex)
    (Dn := fun n => packWhite ∘ finiteSheet (B n) (L n)) (A := packWhite ∘ whiteSheet W)
    W B μ hp hk b hg hg' hv hz (fun n => finite_record (B n) (L n) (fun _ => 0))
    (white_record_full W) (encode_law packWhite_cont law)
  exact ⟨hw,decode_law (e := packWhite) (d := Prod.fst ∘ unpack)
    (continuous_fst.comp unpack_cont) sheet_unpack hi,hr⟩

/-- More generally the prelimit may retain any actual count channel. The
same channel is returned in the joint law, without any projection loss. -/
theorem stable_channels (D : MarkedPRM α P F)
    (B : ∀ n, MarkedPRM α (Pn n) (Fn n)) (μ : FiniteMeasure ℝ)
    (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (b : Scheme α.val) (hg : 1/(α.val:ℝ) ≤ γ) (hg' : γ < 1)
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    (C : ∀ n, Ωn n → Counts)
    (law : TendstoInDistribution
      (fun n ω => (path (stage (B n) (truncated α (hp n)) μ b (hp n) (stable_range α hg hg')) ω,
        (finiteSheet (B n) (truncated α (hp n)) ω,C n ω)))
      atTop (fun ω => (Z ω,fullArray D .all ω)) Pn P) :
    ∃ H : ℝ≥0 → Test → Ω → ℝ,
      (∀ g, Good g → Compensated D (timeMarkField 1 (amplitude b γ v) g)
        (fun t => H t g) ∧ Adapted F (fun t => H t g) ∧ ∀ ω, IsCadlag fun t => H t g ω) ∧
      FullLaw Pn P
        (fun n => path (stage (B n) (truncated α (hp n)) μ b (hp n) (stable_range α hg hg')))
        Z (fun n ω => (finiteSheet (B n) (truncated α (hp n)) ω,C n ω)) (fullArray D .all)
        (fun n => pre (B n) (truncated α (hp n)) b γ
          (stage (B n) (truncated α (hp n)) μ b (hp n) (stable_range α hg hg'))) H ∧
      Recovered P F α.val μ v H := by
  let L := fun n => truncated α (hp n)
  obtain ⟨H,hH,hi,hr⟩ := stable_arrays (idx := gridIndex)
    (Dn := fun n ω => pack (finiteSheet (B n) (L n) ω,C n ω)) (A := pack ∘ fullArray D .all)
    D B μ hp hk b hg hg' hv hz (fun n => finite_record (B n) (L n) (C n))
    (stable_record_full D) (encode_law pack_cont law)
  exact ⟨H,hH,decode_law (e := pack) unpack_cont unpack_pack hi,hr⟩

/-- Stable finite scheme with the full, untruncated PRM count channel from
the same B n. Both the sheet and the count channel remain in the output. -/
theorem stable_full (D : MarkedPRM α P F)
    (B : ∀ n, MarkedPRM α (Pn n) (Fn n)) (μ : FiniteMeasure ℝ)
    (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (b : Scheme α.val) (hg : 1/(α.val:ℝ) ≤ γ) (hg' : γ < 1)
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    (law : TendstoInDistribution
      (fun n ω => (path (stage (B n) (truncated α (hp n)) μ b (hp n) (stable_range α hg hg')) ω,
        finiteData (B n) (hp n) ω))
      atTop (fun ω => (Z ω,fullArray D .all ω)) Pn P) :
    ∃ H : ℝ≥0 → Test → Ω → ℝ,
      (∀ g, Good g → Compensated D (timeMarkField 1 (amplitude b γ v) g)
        (fun t => H t g) ∧ Adapted F (fun t => H t g) ∧ ∀ ω, IsCadlag fun t => H t g ω) ∧
      FullLaw Pn P
        (fun n => path (stage (B n) (truncated α (hp n)) μ b (hp n) (stable_range α hg hg')))
        Z (fun n => finiteData (B n) (hp n)) (fullArray D .all)
        (fun n => pre (B n) (truncated α (hp n)) b γ
          (stage (B n) (truncated α (hp n)) μ b (hp n) (stable_range α hg hg'))) H ∧
      Recovered P F α.val μ v H :=
  stable_channels D B μ hp hk b hg hg' hv hz (fun n => countArray (B n) .all) law

end SHEClosed.Actual.PathSpace.Group08
#print axioms SHEClosed.Actual.PathSpace.Group08.gaussian_full
#print axioms SHEClosed.Actual.PathSpace.Group08.stable_channels
#print axioms SHEClosed.Actual.PathSpace.Group08.stable_full
