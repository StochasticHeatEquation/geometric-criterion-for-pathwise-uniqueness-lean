import Unified.Local16.StrongSharedKernel
import DS5Physical

/-! B106 regularization on the identical full rational marked array or
    white record. The latter records sqrt 2 times raw white noise. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified Unified.Stable SheTheorem
open Unified.Local16 Strong
open G23.JointLaw (Regular WhiteData MarkedData MarkedLaw WhiteLaw whiteRecord)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEUnified.Group22.PathReader (leftDensity fromPath fromPath_measurable)
open Group17.StableArray (Data fullArray Sheet)
open DS5.Box DS5.Mass DS5.Results
open Unified.Couple (whiteCode WhiteIndex whiteRect)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Accepted
set_option maxHeartbeats 640000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {E : Type} [MeasurableSpace E] {γ ξ : ℝ} {a : Index}

def marked_reg (a : Index) (ξ : ℝ) (hξ : 0 < ξ) (A : Set ℝ) (ha : OrdConnected A)
    (hb : Bornology.IsBounded A) : Regular a.val :=
  ⟨active a ξ hξ A ha hb,by unfold active; intro h; cases h⟩

def white_reg (ξ : ℝ) (hξ : 0 < ξ) : Regular 2 :=
  ⟨everywhere ξ hξ,by unfold everywhere; intro h; cases h⟩

def read (f : Reader E) : Paths.Field (FiniteMeasure ℝ × E) :=
  fun t p y => fromPath t (f p).val y

theorem read_meas {f : Reader E} (hf : Measurable f) :
    Measurable (fld (read f)) := by
  have h : Measurable (fun p : (FiniteMeasure ℝ × E) × XY =>
      ((p.2.1,(f p.1).val),p.2.2)) :=
    (measurable_snd.fst.prodMk (measurable_subtypeVal.comp
      (hf.comp measurable_fst))).prodMk measurable_snd.snd
  exact (fromPath_measurable.comp h).coe_nnreal_real

def evaluate (f : Reader E) (g : Ω → FiniteMeasure ℝ) (Z : Ω → E) : Paths.Process Ω :=
  fun t ω => (f (g ω,Z ω)).val t

theorem read_eq (f : Reader E) (g : Ω → FiniteMeasure ℝ) (Z : Ω → E) :
    Freeze.rule (read f) g Z = leftDensity (evaluate f g Z) := rfl

def index (i : Sheet .all) : WhiteIndex := (i.1.1.1,i.1.1.2,i.1.2.1,i.1.2.2)
def encode (z : Code) : WhiteData := fun i => Real.sqrt 2 * z (index i)

theorem encode_meas : Measurable encode :=
  measurable_pi_iff.mpr fun i => measurable_const.mul (measurable_pi_apply _)

theorem original (W : WhiteNoise P F) (ω : Ω) : encode (whiteCode W ω) = whiteRecord W ω := rfl

theorem translated (W : WhiteNoise P F) (ω : Ω) (i : Sheet .all) :
    encode (shiftedCode W ω) i = whiteRecord W ω i +
      Real.sqrt 2 * (volume.real ((whiteRect (index i)).carrier ∩ Gauss.rect.carrier) /
        Real.sqrt (volume.real Gauss.rect.carrier)) := by
  rw [encode,shiftedCode,mul_add,← original]
  rfl

def recode (f : Reader WhiteData) : Reader Code := fun p => f (p.1,encode p.2)
theorem recode_meas {f : Reader WhiteData} (hf : Measurable f) :
    Measurable (recode f) := hf.comp (measurable_fst.prodMk (encode_meas.comp measurable_snd))

theorem read_recode (f : Reader WhiteData) (W : WhiteNoise P F) (x : FiniteMeasure ℝ) :
    Freeze.rule (read (recode f)) (fun _ => x) (whiteCode W) =
      leftDensity (track (onInput f x (whiteRecord W))) := rfl

#print axioms read_meas
#print axioms original
#print axioms translated
#print axioms read_recode
end DS5.Accepted
