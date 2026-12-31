import Unified.Local19.BernsteinTransform
import Unified.Local19.Rodrigues

/-! The 24M parameter hypothesis is discharged on the actual 55 × 22
amplitude nodes. The table remains the same one across parameter boxes. -/

noncomputable section

namespace Unified.Local19.Legendre19

set_option maxRecDepth 8192

variable (L : Legendre19) {T : TestedTable} (a : L.rule.Assembly amplitudeNode T)
  (r : Fin 55) (c : Fin 20 → ℝ) {M : ℝ}

theorem cert_table (hc : ∀ i, |c i| ≤ M) (k : Fin 22)
    {x β : ℝ} (hx : x ∈ globalX.interval) (hβ : β ∈ globalBeta.interval) :
    |polyTransform c x β (amplitudeNode r k) - (L.table a).read r k c x β| ≤
      tableTolerance * M :=
  Rule19.Assembly.cert_table a L.normalized.gauss r c ((abs_nonneg _).trans (hc 0))
    hc k (polyTransform_discs (amplitude_mem r k) c hc) hx hβ

def transform (hc : ∀ i, |c i| ≤ M)
    (ha : ∀ x ∈ globalX.interval, ∀ β ∈ globalBeta.interval,
      AmplitudeDiscs (positivePanel r) (polyTransform c x β) M) :
    Transform (L.table a) r (positivePanel r) rfl M :=
  Rule19.Assembly.transform a L.normalized.gauss r c hc
    (fun k => polyTransform_discs (amplitude_mem r k) c hc) ha

end Unified.Local19.Legendre19
