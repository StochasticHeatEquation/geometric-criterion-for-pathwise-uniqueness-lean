import TriHeatDiff
import Unified.Local16.StrongCoefficient
import Unified.Theory12.Response
import Unified.Theory10.UniqueFull

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16 ProbabilityTheory
open scoped NNReal ENNReal Topology Unified.Conv RealInnerProductSpace BoundedContinuousFunction
open Unified.Group16Stop Unified.LinearInputs16
open Unified.Couple.Lip (slice)
open Unified.Stable Unified.Theory10 SHEUnified.TriHeat
open Unified.Theory12 (response response_pred)
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity
noncomputable section
namespace Unified.Laplace30.DualOrder.Line34
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {δ : Stable.Index} {D : MarkedPRM δ P F} {γ : ℝ} {b : Local16.Strong.Fixed δ.val}
    {f g : ScalarField Ω} {S R T : ℝ≥0} {η M : ℝ} {ν : FiniteMeasure ℝ}
    {ok : RootAux.Admissible δ.val γ}

/-- Exactly the fixed regularization, extended to signed Picard iterates by positive part. -/
def amp34 (b : Local16.Strong.Fixed δ.val) (γ : ℝ) (f : ScalarField Ω) :=
  response b.A b.ξ γ id f

theorem gamma0 (ok : RootAux.Admissible δ.val γ) : 0 ≤ γ :=
  (div_nonneg zero_le_one (zero_lt_one.trans ok.lower).le).trans ok.power

omit m in
theorem amp34_off (b : Local16.Strong.Fixed δ.val) (γ : ℝ) (f : ScalarField Ω)
    (t : ℝ≥0) (ω : Ω) {y : ℝ} (hy : y ∉ b.A) : amp34 b γ f t ω y = 0 := by
  simp [amp34,response,Couple.shifted,hy]

omit m in
theorem amp34_nn (b : Local16.Strong.Fixed δ.val) (ok : RootAux.Admissible δ.val γ)
    (f : ScalarField Ω) (t : ℝ≥0) (ω : Ω) (y : ℝ) : 0 ≤ amp34 b γ f t ω y := by
  unfold amp34 response Couple.shifted
  apply Set.indicator_nonneg
  intro _ _
  exact sub_nonneg.mpr (Real.rpow_le_rpow b.pos.le
    (le_add_of_nonneg_left (le_max_left _ _)) (gamma0 ok))

omit m in
theorem amp34_lip (b : Local16.Strong.Fixed δ.val) (ok : RootAux.Admissible δ.val γ)
    (f g : ScalarField Ω) (t : ℝ≥0) (ω : Ω) (y : ℝ) :
    ‖(amp34 b γ f - amp34 b γ g) t ω y‖ ≤ b.lip γ * ‖(f-g) t ω y‖ := by
  simpa only [amp34,response,Pi.sub_apply,id_eq,Real.norm_eq_abs,Local16.Strong.Fixed.lip]
    using Couple.shifted_lipschitz b.A y b.pos (gamma0 ok) ok.sub.le (g t ω y) (f t ω y)

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem amp34_pred (b : Local16.Strong.Fixed δ.val) (γ : ℝ) (hf : PredictableField F f) :
    PredictableField F (amp34 b γ f) :=
  response_pred b.interval.convex _ _ measurable_id hf

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem amp34_mem (b : Local16.Strong.Fixed δ.val) (ok : RootAux.Admissible δ.val γ)
    (hf : Weighted P F S η f) : Weighted P F S η (amp34 b γ f) := by
  have hp := amp34_pred b γ hf.1
  refine ⟨hp,ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.2)
    (norm_le_of_field (l:=b.lip γ) hp hf.1 ?_)⟩
  intro t ω y
  exact Theory12.emit_bound b.pos (gamma0 ok) ok.sub.le b.A id (f t ω) y

def quot34 (b : Local16.Strong.Fixed δ.val) (γ : ℝ) (f g : ScalarField Ω) : ScalarField Ω :=
  (amp34 b γ f - amp34 b γ g) / (f-g)

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem quot34_mul (b : Local16.Strong.Fixed δ.val) (ok : RootAux.Admissible δ.val γ)
    (hf : PredictableField F f) (hg : PredictableField F g) :
    Multiplier F b.A (quot34 b γ f g) (b.lip γ) := by
  have hl : 0 ≤ b.lip γ := mul_nonneg (gamma0 ok) (Real.rpow_nonneg b.pos.le _)
  refine ⟨?_,hl,?_,?_⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact Measurable.div (pred_sub (amp34_pred b γ hf) (amp34_pred b γ hg)) (pred_sub hf hg)
  · intro t ω y
    simp only [quot34,Pi.div_apply,Pi.sub_apply,norm_div]
    by_cases he : f t ω y - g t ω y = 0
    · simp [he,hl]
    exact (div_le_iff₀ (norm_pos_iff.mpr he)).mpr (amp34_lip b ok f g t ω y)
  intro t ω y hy
  simp [quot34,amp34_off b γ f t ω hy,amp34_off b γ g t ω hy]

omit m in
theorem quot34_drive (b : Local16.Strong.Fixed δ.val) (γ : ℝ)
    (f g : ScalarField Ω) (S : ℝ≥0) :
    drive freeHeat S (quot34 b γ f g) (f-g) =
      SHEUnified.TriHeat.input S (amp34 b γ f) - SHEUnified.TriHeat.input S (amp34 b γ g) := by
  funext t ω y
  simp only [drive,SHEUnified.TriHeat.input,scalar,freeHeat,quot34,Pi.sub_apply,Pi.div_apply,one_mul]
  by_cases he : f t ω y = g t ω y
  · simp [he,amp34,response]
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr he),sub_smul]
  split <;> simp

omit m in
theorem quot34_zero (b : Local16.Strong.Fixed δ.val) (γ : ℝ)
    (f : ScalarField Ω) (S : ℝ≥0) :
    drive freeHeat S (quot34 b γ f 0) f = SHEUnified.TriHeat.input S (amp34 b γ f) := by
  have he : amp34 b γ (0 : ScalarField Ω) = 0 := by
    funext t ω y
    simp [amp34,response,Couple.shifted,Set.indicator]
  have hz : SHEUnified.TriHeat.input S (0 : ScalarField Ω) = 0 := by
    funext t ω y
    simp [SHEUnified.TriHeat.input,drive]
  simpa only [he,hz,sub_zero] using quot34_drive b γ f 0 S

variable {B : Integral P F S} {c : ℝ}
def step34 (B : Integral P F S) (b : Local16.Strong.Fixed δ.val)
    (γ c : ℝ) (ν : FiniteMeasure ℝ) (f : ScalarField Ω) : ScalarField Ω :=
  heat Ω ν + K B freeRows (scalar Ω 1) (scalar Ω c) (amp34 b γ f)

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem step34_mem (ha : ScalarAdapted B) (b : Local16.Strong.Fixed δ.val)
    (ok : RootAux.Admissible δ.val γ) (hη : 0 < η)
    (hf : Weighted P F S η f) : Weighted P F S η (step34 B b γ c ν f) := by
  have hg := amp34_mem b ok hf
  have hs := linear_mild_inputs B ha freeRows (scalar_mul F 1) (scalar_mul F c)
    (hg.field hη)
  exact (heat_weighted ν hη).add ⟨hs.1.pred,ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.2) (hs.2.2 η hη (energy_fin hg.2))⟩

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem step34_diff (ha : ScalarAdapted B) (b : Local16.Strong.Fixed δ.val)
    (ok : RootAux.Admissible δ.val γ) (hη : 0 < η)
    (hf : Weighted P F S η f) (hg : Weighted P F S η g) :
    normη P S η (step34 B b γ c ν f - step34 B b γ c ν g) ≤
      ENNReal.ofReal (lipRate B c η * b.lip γ) * normη P S η (f-g) := by
  have hf' := amp34_mem b ok hf
  have hg' := amp34_mem b ok hg
  have hs := K_sub_ae B ha freeRows (scalar_mul F 1) (scalar_mul F c)
    (hf'.field hη) (hg'.field hη)
  have hl := linear_mild_inputs B ha freeRows (scalar_mul F 1) (scalar_mul F c)
    ((hf'.sub hg').field hη)
  rw [step34,step34,add_sub_add_left_eq_sub,← norm_congr hs,
    ENNReal.ofReal_mul (lipRate_nn B c hη),mul_assoc]
  exact (hl.2.2 η hη (energy_fin (hf'.sub hg').2)).trans
    (mul_le_mul_right (norm_le_of_field (pred_sub hf'.1 hg'.1)
      (pred_sub hf.1 hg.1) (amp34_lip b ok f g)) _)

theorem solve34 (B : Integral P F S) (ha : ScalarAdapted B) (b : Local16.Strong.Fixed δ.val)
    (ok : RootAux.Admissible δ.val γ) (c : ℝ) (ν : FiniteMeasure ℝ) :
    ∃ f, Group16Stop.FieldL2 P F S f ∧ Group16Stop.FieldL2 P F S (amp34 b γ f) ∧
    (∃ η : ℝ, 0 < η ∧ Weighted P F S η f) ∧
    ∀ᵐ ω ∂P, slice f ω =ᵐ[Clock.spaceTime S]
      mildValue S ν c (amp34 b γ f) (B.vector (SHEUnified.TriHeat.input S (amp34 b γ f))) ω := by
  obtain ⟨η,hη,hl⟩ := choose_rate B c (b.lip γ)
  obtain ⟨f,hf,he⟩ := predictable_fixed (P:=P) (F:=F) (S:=S) (η:=η)
    (step34 B b γ c ν) (fun _ => step34_mem ha b ok hη)
    _ (Real.toNNReal_lt_one.mpr hl) (fun _ _ => step34_diff ha b ok hη)
  have hg := (amp34_mem b ok hf).field hη
  refine ⟨f,hf.field hη,hg,⟨η,hη,hf⟩,?_⟩
  filter_upwards [he,(maps B ha freeRows (scalar_mul F 1) (scalar_mul F c) hg).2] with ω hw hx
  exact hw.trans ((heat_eq S ν ω).add hx)

end Unified.Laplace30.DualOrder.Line34
end
