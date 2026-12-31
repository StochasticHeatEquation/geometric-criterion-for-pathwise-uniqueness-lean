import Unified.CoupleSeparation
import Unified.CoupleDirac
import Unified.CoupleWhiteCode
import Unified.CoupleJumpCode
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified.Couple Unified.Stable
open scoped NNReal ENNReal Topology
namespace SHEG14.VarianceLaw
variable {Ω Δ E : Type*} {NΩ AΩ : MeasurableSpace Ω} {NΔ : MeasurableSpace Δ}
    [m : MeasurableSpace Ω] [d : MeasurableSpace Δ]
    [e : MeasurableSpace E] {P : Measure Ω} {Q : Measure Δ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

def residual (P : Measure Ω) (N : MeasurableSpace Ω) (f : Ω → ℝ) :=
  ∫ ω, (f ω - P[f|N] ω)^2 ∂P

theorem residual_eq_condVar (hn : NΩ ≤ m) (f : Ω → ℝ) :
    residual P NΩ f = ∫ ω, condVar NΩ f P ω ∂P := by
  rw [condVar,integral_condExp hn]
  rfl

/-- Conditional expectation is exactly transported by a measure-preserving
map, with conditioning σ-algebra pulled back by that same map. -/
theorem condExp_pull {φ : Ω → Δ} (hφ : MeasurePreserving φ P Q)
    (hN : NΔ ≤ d) {f : Δ → ℝ} (hf : Integrable f Q)
    (hm : Measurable f) :
    P[f ∘ φ|NΔ.comap φ] =ᵐ[P] (Q[f|NΔ]) ∘ φ := by
  have hle : NΔ.comap φ ≤ m := (MeasurableSpace.comap_mono hN).trans hφ.measurable.comap_le
  have hce : Measurable (Q[f|NΔ]) := stronglyMeasurable_condExp.measurable.mono hN le_rfl
  have hφN : Measurable[NΔ.comap φ,NΔ] φ := measurable_iff_comap_le.mpr le_rfl
  have hi : Integrable (f ∘ φ) P := (hφ.integrable_comp hm.aestronglyMeasurable).mpr hf
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle hi
    (fun _ _ _ => ((hφ.integrable_comp hce.aestronglyMeasurable).mpr integrable_condExp).integrableOn)
    ?_ (stronglyMeasurable_condExp.measurable.comp hφN).aestronglyMeasurable).symm
  rintro _ ⟨A,hA,rfl⟩ _
  have hA' := hN A hA
  calc
    _ = ∫ y in A, Q[f|NΔ] y ∂Q := by
      exact (setIntegral_map (μ:=P) (g:=φ) hA' hce.aestronglyMeasurable
        hφ.measurable.aemeasurable).symm.trans (by rw [hφ.map_eq])
    _ = ∫ y in A, f y ∂Q := setIntegral_condExp hN hf hA
    _ = _ := by
      rw [← hφ.map_eq,setIntegral_map hA' hm.aestronglyMeasurable hφ.measurable.aemeasurable]
      rfl

theorem residual_pull {φ : Ω → Δ} (hφ : MeasurePreserving φ P Q)
    (hN : NΔ ≤ d) {f : Δ → ℝ} (hf : Integrable f Q)
    (hm : Measurable f) :
    residual P (NΔ.comap φ) (f ∘ φ) = residual Q NΔ f := by
  unfold residual
  have hce : Measurable (Q[f|NΔ]) := stronglyMeasurable_condExp.measurable.mono hN le_rfl
  have hk : Measurable (fun x => (f x-Q[f|NΔ] x)^2) := (hm.sub hce).pow_const 2
  calc
    _ = ∫ ω, (f (φ ω) - Q[f|NΔ] (φ ω))^2 ∂P := by
      apply integral_congr_ae
      filter_upwards [condExp_pull hφ hN hf hm] with ω hw
      exact congrArg (fun z : ℝ => (f (φ ω)-z)^2) hw
    _ = _ := Gap.change_law hφ hk

/-- The bounded observable's expected residual variance depends only on the
joint law of that observable and the canonical noise code. -/
theorem residual_joint_law
    {f : Ω → ℝ} {g : Δ → ℝ} {L : Ω → E} {K : Δ → E}
    (hf : Measurable f) (hg : Measurable g) (hL : Measurable L) (hK : Measurable K)
    (hi : Integrable f P)
    (he : P.map (fun ω => (f ω,L ω)) = Q.map (fun x => (g x,K x))) :
    residual P (e.comap L) f = residual Q (e.comap K) g := by
  let φ := fun ω => (f ω,L ω)
  let ψ := fun x => (g x,K x)
  let R := P.map φ
  have hφ : MeasurePreserving φ P R := ⟨hf.prodMk hL,rfl⟩
  have hψ : MeasurePreserving ψ Q R := ⟨hg.prodMk hK,he.symm⟩
  letI : IsProbabilityMeasure R := ⟨by
    change P.map φ univ = 1
    rw [Measure.map_apply hφ.measurable MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hN : e.comap (Prod.snd : ℝ × E → E) ≤ (inferInstance : MeasurableSpace (ℝ × E)) :=
    measurable_snd.comap_le
  have hiR : Integrable (Prod.fst : ℝ × E → ℝ) R :=
    (hφ.integrable_comp measurable_fst.aestronglyMeasurable).mp hi
  have hleft : (e.comap (Prod.snd : ℝ × E → E)).comap φ = e.comap L := by
    rw [MeasurableSpace.comap_comp]
    rfl
  have hright : (e.comap (Prod.snd : ℝ × E → E)).comap ψ = e.comap K := by
    rw [MeasurableSpace.comap_comp]
    rfl
  rw [← hleft,← hright]
  exact (residual_pull hφ hN hiR measurable_fst).trans
    (residual_pull hψ hN hiR measurable_fst).symm

theorem residual_same_sigma 
    (hn : NΩ ≤ m) (ha : AΩ ≤ NΩ)
    (hc : ∀ S : Set Ω, MeasurableSet[NΩ] S → ∃ T : Set Ω, MeasurableSet[AΩ] T ∧ S =ᵐ[P] T)
    {f : Ω → ℝ} (hf : Integrable f P) :
    residual P AΩ f = residual P NΩ f := by
  unfold residual
  exact integral_congr_ae ((same_projection hn ha hc hf).mono fun ω hw => by dsimp only; rw [hw])

variable {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 d} [F.IsComplete P]
    {a : Index} {W : WhiteNoise P F} {V : WhiteNoise Q G}
    {D : MarkedPRM a P F} {J : MarkedPRM a Q G}

theorem white_code_residual (f : Ω → ℝ) (hf : Integrable f P) :
    residual P (MeasurableSpace.comap (whiteCode W) inferInstance) f =
      residual P (whiteInput W) f :=
  residual_same_sigma (whiteInput_le W) (whiteCode_le W) (whiteCode_complete W) hf

theorem jump_code_residual (f : Ω → ℝ) (hf : Integrable f P) :
    residual P (MeasurableSpace.comap (jumpCode D) inferInstance) f =
      residual P (jumpInput D) f :=
  residual_same_sigma (jumpInput_le D) (jumpCode_le D) (jumpCode_complete D) hf

end SHEG14.VarianceLaw
#print axioms SHEG14.VarianceLaw.condExp_pull
#print axioms SHEG14.VarianceLaw.residual_joint_law
#print axioms SHEG14.VarianceLaw.white_code_residual
#print axioms SHEG14.VarianceLaw.jump_code_residual
