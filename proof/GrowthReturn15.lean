import GrowthStrong15
import Unified.Local17.UnitMean
import Unified.Local17.HalfScale
import Unified.Local17.BoxSequence

noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory SheTheorem Unified
open Unified.Couple Local16 Stable
open Unified.Local17.Physical (powerIndex)
open Unified.ManyLog (LogGain)
open scoped NNReal ENNReal
namespace SHEUnified.DC30.Growth15
universe v
variable {α γ ρ c C H ε : ℝ}

open Unified.Local17 (readQ probe)
open Unified.Local17.Physical (Law actualLaw focus moment focus_probe radiusLimit transition)
open Unified.ManyLog (Return)
universe w
variable {K L : Law} {σ b : ℝ}

/-- The actual transition law is fixed once the parameters and universe are fixed. -/
theorem same_law (hK : actualLaw.{w} K α γ) (hL : actualLaw.{w} L α γ) :
    K = L := by
  rcases hK with ⟨g,e,rfl,_⟩ | ⟨a,g,e,rfl,_⟩ <;>
    rcases hL with ⟨g',e',rfl,_⟩ | ⟨a',g',e',rfl,_⟩
  · rfl
  · exact (a'.property.2.ne (e'.symm.trans e)).elim
  · exact (a.property.2.ne (e.symm.trans e')).elim
  · have eq : a = a' := Subtype.ext (e.symm.trans e')
    subst a'
    rfl

/-- Point-mass readout in the return convention. -/
def readStart (K : Law) (k h : ℝ) : ℝ :=
  let δ₀ : FiniteMeasure ℝ := ⟨Measure.dirac (0:ℝ),inferInstance⟩
  ∫ μ : FiniteMeasure ℝ,
    (let z := h^(-k) * moment μ h
     z * Real.exp (-z)) ∂K (1-h).toNNReal δ₀

def readBounds (K : Law) (k ρ : ℝ) : Prop :=
  ∃ c C h₀ : ℝ, 0 < c ∧ c ≤ C ∧ 0 < h₀ ∧ h₀ < 1 ∧ ∀ h ∈ Set.Ioc (0:ℝ) h₀,
    c * h^ρ ≤ readStart K k h ∧ readStart K k h ≤ C * h^ρ

theorem return_iff_same_law (hK : actualLaw.{w} K α γ) :
    Return.{w} α γ ρ ↔ readBounds K (powerIndex α γ) ρ := by
  constructor
  · rintro ⟨L,hL,q⟩
    rw [same_law hK hL]
    exact q
  · exact fun q => ⟨K,hK,q⟩

/-- V11's testJ and atom, with their definitions unfolded.
    This uses the very same transition kernel and requires no extra normalization. -/
theorem readQ_start (K : Law) (k : ℝ) {h : ℝ} (hh : 0 < h) :
    readQ K focus k h (fun ν => Unified.Local17.probe (Unified.Local17.Physical.moment ν 1))
      (⟨Measure.dirac (0:ℝ),inferInstance⟩ : FiniteMeasure ℝ) = readStart K k h := by
  unfold readQ readStart
  apply integral_congr_ae
  refine ae_of_all _ fun μ => ?_
  dsimp only
  rw [focus_probe hh zero_lt_one, mul_one]
  rfl

/-- The two-sided estimate of the V11 paper witness, on the original law. -/
def spectralRead (K : Law) (k ρ : ℝ) : Prop :=
  ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ h ∈ Set.Ioc (0:ℝ) 1,
    let q := readQ K focus k h (fun ν => Unified.Local17.probe (Unified.Local17.Physical.moment ν 1))
      (⟨Measure.dirac (0:ℝ),inferInstance⟩ : FiniteMeasure ℝ)
    l * h^ρ ≤ q ∧ q ≤ u * h^ρ

theorem bounds_of_spectral {k : ℝ} (h : spectralRead K k ρ) : readBounds K k ρ := by
  obtain ⟨l,u,hl,_,p⟩ := h
  refine ⟨l,max l u,1/2,hl,le_max_left ..,by norm_num,by norm_num,?_⟩
  intro s hs
  have e := p s ⟨hs.1,hs.2.trans (by norm_num)⟩
  dsimp only at e
  rw [readQ_start K k hs.1] at e
  exact ⟨e.1,e.2.trans (mul_le_mul_of_nonneg_right (le_max_right ..)
    (Real.rpow_nonneg hs.1.le _))⟩

theorem exponent_le {k : ℝ} (h : readBounds K k ρ) (g : readBounds K k σ) :
    σ ≤ ρ := by
  obtain ⟨c,C,u,hc,_,hu,_,f⟩ := h
  obtain ⟨d,D,v,hd,hd',hv,_,q⟩ := g
  have hD := hd.trans_le hd'
  by_contra! bad
  let r := σ - ρ
  have hr : 0 < r := sub_pos.mpr bad
  let m := c / (2*D)
  have hm : 0 < m := by unfold m; positivity
  let s := min (min u v) (m^r⁻¹)
  have hs : 0 < s := lt_min (lt_min hu hv) (by positivity)
  have su : s ≤ u := (min_le_left ..).trans (min_le_left ..)
  have sv : s ≤ v := (min_le_left ..).trans (min_le_right ..)
  have e := (f s ⟨hs,su⟩).1.trans (q s ⟨hs,sv⟩).2
  have z : s^r ≤ m := by
    have p := Real.rpow_le_rpow hs.le (show s ≤ m^r⁻¹ from min_le_right ..) hr.le
    rwa [← Real.rpow_mul hm.le,inv_mul_cancel₀ hr.ne',Real.rpow_one] at p
  have j : σ = r + ρ := (sub_add_cancel σ ρ).symm
  rw [j,Real.rpow_add hs,← mul_assoc] at e
  have e' := le_of_mul_le_mul_right e (Real.rpow_pos_of_pos hs ρ)
  have f' : D*m = c/2 := by unfold m; field_simp
  have l := e'.trans (mul_le_mul_of_nonneg_left z hD.le)
  linarith

theorem exponent_unique (h : Return.{w} α γ ρ) (g : Return.{w} α γ σ) : ρ = σ := by
  obtain ⟨K,hK,f⟩ := h
  have p := (return_iff_same_law hK).mp g
  exact le_antisymm (exponent_le p f) (exponent_le f p)

/-- Identify each literal return exponent with the exponent of this same K.
    The radius is transported at the existing b, with no reselection. -/
theorem same_exponent_radius (h : Return.{w} α γ ρ)
    (hK : actualLaw.{w} K α γ) (spec : spectralRead K (powerIndex α γ) σ)
    (r : radiusLimit (transition K (powerIndex α γ) b) (b^σ)) :
    ρ = σ ∧ radiusLimit (transition K (powerIndex α γ) b) (b^ρ) := by
  have e := exponent_unique h ((return_iff_same_law hK).mpr (bounds_of_spectral spec))
  exact ⟨e,e.symm ▸ r⟩

end SHEUnified.DC30.Growth15
end
