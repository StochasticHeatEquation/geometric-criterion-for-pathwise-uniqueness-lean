import DS5JointGap

/-! In original units the Gaussian edit is a shift by one normalized
    rectangle coordinate and the other edit moves just one bounded mark.
    No bound uniform over the index of the determining array is used. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Grid
set_option maxHeartbeats 1400000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u w
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {q H a K A h k b R c C U V : ℝ}
  {p n : Trial P F q H a K A h} {X : Paths.Process Ω} {θ η : Ω → Ω} {δ : Ω → State}
  {E : Type} [MeasurableSpace E] {N : Ω → E} {μ : State} {r : ℝ≥0}
  {S T : Set Ω} {L : ℝ≥0}
open SHEUnified.PairFive (labels finite_labels)
open Dot03Separation (Wp Wm)
open DS5.Detection
variable {β D α γ c₂ p₀ ξ M m₀ : ℝ} {hq : 2 < q} {hk : 0 < K}
  {z : Stage.{u,w} q H a β K A D hq hk}
  {Y : Paths.Process z.Ω} {T₀ : labels z.h → z.Ω → z.Ω}
open scoped BoundedContinuousFunction
variable {I : Type*} [Countable I]
  {Δ : Type*} [MeasurableSpace Δ] {Q : Measure Δ} [IsProbabilityMeasure Q]
  {Y₀ : Paths.Process Δ} {J : Δ → I → ℝ}
  {Z : ℕ → Stage.{u,w} q H a β K A D hq hk}
  {Xₙ : ∀ i, Paths.Process (Z i).Ω} {Tₙ : ∀ i, labels (Z i).h → (Z i).Ω → (Z i).Ω}
  {G : ∀ i, (Z i).Ω → I → ℝ}
open Unified.Couple Unified.Stable
abbrev GaussianAt (z : Stage.{u,w} q H a β K A D hq hk) :=
  letI := z.m
  letI := z.pr
  WhiteNoise z.P z.F
abbrev PoissonAt (j : Stable.Index) (z : Stage.{u,w} q H a β K A D hq hk) :=
  letI := z.m
  letI := z.pr
  MarkedPRM j z.P z.F

def box (s x h : ℝ) :=
  Icc (s+h/4) (s+h/2) ×ˢ Icc (x-Real.sqrt h/4) (x+Real.sqrt h/4)

theorem box_volume (s x : ℝ) (hh : 0 < h) :
    volume.real (box s x h) = h * Real.sqrt h / 8 := by
  rw [box,Measure.real,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by linarith [Real.sqrt_nonneg h])]
  ring

def Shift (z : Stage.{u,w} q H a β K A D hq hk)
    (T : labels z.h → z.Ω → z.Ω) (W : GaussianAt z) : Prop :=
  letI := z.m
  letI := z.pr
  ∀ (e : labels z.h) j, let B := box (e.val.1-z.h) e.val.2 z.h
         ∀ᵐ x ∂z.P.restrict (z.d true e).cut,
           whiteCode W (T e x) j = whiteCode W x j +
             volume.real ((whiteRect j).carrier ∩ B) / Real.sqrt (volume.real B)

def OneMark (z : Stage.{u,w} q H a β K A D hq hk) (T : labels z.h → z.Ω → z.Ω)
    {j : Stable.Index} (N : PoissonAt j z) (B : ℝ) : Prop :=
  letI := z.m
  letI := z.pr
  ∀ e, ∀ᵐ x ∂z.P.restrict (z.d true e).cut, ∃ p p' : Point,
    p.2.2 ≤ B * z.h ^ (3/(2*j.val)) ∧ p'.2.2 ≤ B * z.h ^ (3/(2*j.val)) ∧
    N.N (T e x) + Measure.dirac p = N.N x + Measure.dirac p'

theorem shifted (W : ∀ i, GaussianAt (Z i))
    (mesh : Tendsto (fun i => (Z i).h) atTop (𝓝 0))
    (sh : ∀ᶠ i in atTop, Shift (Z i) (Tₙ i) (W i)) :
    Quiet Z Tₙ (fun i => letI := (Z i).m; letI := (Z i).pr; whiteCode (W i)) c C := by
  letI : ∀ i, MeasurableSpace (Z i).Ω := fun i => (Z i).m
  letI : ∀ i, IsProbabilityMeasure (Z i).P := fun i => (Z i).pr
  intro j ε hε
  have small : Tendsto (fun i => Real.sqrt ((Z i).h * Real.sqrt (Z i).h / 8))
      atTop (𝓝 0) := by simpa using ((mesh.mul mesh.sqrt).div_const 8).sqrt
  filter_upwards [sh,small.eventually (gt_mem_nhds hε)] with i hi le
  intro e
  let B := box (e.val.1-(Z i).h) e.val.2 (Z i).h
  have eq : volume.real B = (Z i).h * Real.sqrt (Z i).h / 8 :=
    box_volume _ _ (Z i).hh
  have hp : 0 < volume.real B := by rw [eq]; have := (Z i).hh; positivity
  have hf : volume B ≠ ∞ := fun h => by simp [Measure.real,h] at hp
  filter_upwards [hi e j] with x hx
  intro _
  rw [hx,add_sub_cancel_left]
  exact (white_rect_bound hf hp j).trans_lt (by rw [eq]; exact le)

theorem one (j : Stable.Index) (N : ∀ i, PoissonAt j (Z i)) (B : ℝ)
    (mesh : Tendsto (fun i => (Z i).h) atTop (𝓝 0))
    (move : ∀ᶠ i in atTop, OneMark (Z i) (Tₙ i) (N i) B)
    (raw : ∀ᶠ i in atTop, Available (Z i) (Tₙ i) L m₀ ∧
      (letI := (Z i).m; ∀ e, Measurable (Tₙ i e))) :
    Quiet Z Tₙ (fun i => letI := (Z i).m; letI := (Z i).pr; jumpCode (N i)) c C := by
  letI : ∀ i, MeasurableSpace (Z i).Ω := fun i => (Z i).m
  letI : ∀ i, IsProbabilityMeasure (Z i).P := fun i => (Z i).pr
  intro k ε hε
  have hk : 0 < ((k.1:ℝ)+1)⁻¹ := by positivity
  have hj : 0 < 3/(2*j.val) := by
    have : 1 < j.val := j.property.1
    have : 0 < j.val := by linarith
    positivity
  have small : Tendsto (fun i => B * (Z i).h ^ (3/(2*j.val))) atTop (𝓝 0) := by
    simpa [Real.zero_rpow hj.ne'] using
      (mesh.rpow_const (p:=3/(2*j.val)) (Or.inr hj.le)).const_mul B
  filter_upwards [move,raw,small.eventually (gt_mem_nhds hk)] with i hi hraw le
  intro e
  let R := jumpCell j k
  have vv : ∀ᵐ x ∂(Z i).P.restrict ((Z i).d true e).cut,
      (N i).N (Tₙ i e x) R.carrier = ↑((N i).count R (Tₙ i e x)) :=
    ae_of_ae_map (p:=fun x => (N i).N x R.carrier = ↑((N i).count R x))
      (hraw.2 e).aemeasurable (ae_mono (hraw.1.1 e).dom
        (Measure.ae_smul_measure ((N i).version R) _))
  filter_upwards [hi e,ae_restrict_of_ae ((N i).version R),vv] with x he h₁ h₂
  intro _
  obtain ⟨p,p',hp,hp',eq⟩ := he
  have out : p ∉ R.carrier := jump_off (hp.trans le.le)
  have out' : p' ∉ R.carrier := jump_off (hp'.trans le.le)
  have same := congrArg (fun ν : Measure Point => ν R.carrier) eq
  simp only [add_apply,Measure.dirac_apply' _ R.measurable,
    indicator_of_notMem out,indicator_of_notMem out',add_zero] at same
  have hh : (N i).count R (Tₙ i e x) = (N i).count R x := Nat.cast_injective
    (h₂.symm.trans (same.trans h₁))
  have heq : jumpCode (N i) (Tₙ i e x) k = jumpCode (N i) x k :=
    congrArg (fun n : ℕ => (n:ℝ)) hh
  simpa only [heq,sub_self,abs_zero] using hε

#print axioms box_volume
#print axioms shifted
#print axioms one
end DS5.Grid
