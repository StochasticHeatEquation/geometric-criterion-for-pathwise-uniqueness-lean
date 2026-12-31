import DS5Original
import Unified.CoupleWhiteCode

/-! Restrict the exact positive-time translation to the original countable
    rational rectangle code. All observation formulas are pointwise. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real Unified SheTheorem
open DS5.Box DS5.Moments DS5.Gauss
open Unified.Couple (whiteCode whiteRect WhiteIndex)
open scoped NNReal ENNReal
namespace DS5.Mass
set_option maxHeartbeats 2650000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {γ q K L : ℝ}
abbrev Code := WhiteIndex → ℝ
abbrev Starting := FiniteMeasure ℝ × Code

def positiveIndex (i : WhiteIndex) : PositiveSet :=
  ⟨whiteRect i, by
    intro p hp
    have h : (((i.1:ℝ).toNNReal):ℝ) < p.1 := hp.1.1
    exact lt_of_le_of_lt (by simp) h⟩

def readCode (arr : ArrayW) : Code := fun i => arr (positiveIndex i)
theorem code_meas : Measurable readCode :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

def shiftedCode (W : WhiteNoise P F) (ω : Ω) : Code :=
  fun i => whiteCode W ω i + (volume.real ((whiteRect i).carrier ∩ rect.carrier)) /
    sqrt (volume.real rect.carrier)

theorem original_code (W : WhiteNoise P F) (ω : Ω) :
    readCode (values W ω) = whiteCode W ω := rfl
theorem shifted_code (W : WhiteNoise P F) (ω : Ω) :
    readCode (plus W ω) = shiftedCode W ω := by
  funext i
  change whiteCode W ω i + overlap (whiteRect i) = _
  rw [overlap,normalizer,← div_eq_inv_mul]
  rfl

def project (p : FiniteMeasure ℝ × ArrayW) : Starting := (p.1,readCode p.2)
theorem project_meas : Measurable project :=
  measurable_fst.prodMk (code_meas.comp measurable_snd)

def coded (V : Paths.Field Starting) : Paths.Field (FiniteMeasure ℝ × ArrayW) :=
  fun t x y => V t (project x) y

theorem coded_meas {V : Paths.Field Starting} (h : Measurable (fld V)) :
    Measurable (fld (coded V)) :=
  h.comp ((project_meas.comp measurable_fst).prodMk measurable_snd)

theorem code_moments (hL : 0 < L) (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    (hj : 2*γ < q) (hq : q < 2) (hk : 0 ≤ K) :
    ∃ ξ₀ c C : ℝ, 0 < ξ₀ ∧ 0 < c ∧ 0 < C ∧
      ∀ (W : WhiteNoise P F) (g : Ω → FiniteMeasure ℝ)
        (V : Paths.Field Starting) (ξ : ℝ),
        0 < ξ → ξ ≤ ξ₀ → Measurable[F 0] g → (∀ᵐ ω ∂P, g ω ∈ Local18.box L) →
        Measurable (fld V) →
        let u := fun t ω y => V t (g ω,whiteCode W ω) y
        let v := fun t ω y => V t (g ω,shiftedCode W ω) y
        Paths.PredictableField F.predictable u → PoleReads P F g u γ q K →
        (∀ᵐ ω ∂P, ∀ᵐ p ∂area, fld u (ω,p) ≤ fld v (ω,p)) →
        let S := white ξ γ v
        Measurable S ∧ (∀ᵐ ω ∂P, IsFiniteMeasure (S ω)) ∧
        Bounds P F q c C (fun ω => (S ω).real B) := by
  obtain ⟨ξ₀,c,C,h0,hc,hC,h⟩ := white_moments (P:=P) (F:=F) hL hg hg' hj hq hk
  refine ⟨ξ₀,c,C,h0,hc,hC,?_⟩
  intro W g V ξ hp hl mg hb hm u v hu ht ho
  have e : readOn (coded V) (changed W g) = v := by
    funext t ω y
    change V t (g ω,readCode (plus W ω)) y = _
    rw [shifted_code]
  have k := h W g (coded V) ξ hp hl mg hb (coded_meas hm) hu ht
  dsimp only at k
  rw [e] at k
  exact k ho

#print axioms shifted_code
#print axioms code_moments
end DS5.Mass
