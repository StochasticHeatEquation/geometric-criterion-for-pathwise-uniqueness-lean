import Actual.WhiteTotal
import Actual.WhiteExtension
import Actual.RawMeas
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Cameron–Martin quasi-invariance on the entire canonical white record.
The auxiliary scalar is fresh. The residual need not be proved independent
of the original scalar, since only the law of the reconstructed record is used. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight
namespace DotCM
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}

variable (W : WhiteNoise P F)

def translate (φ : PlaneL) (w : NoiseRecord) : NoiseRecord :=
  fun A => w A + ⟪ind A, φ⟫

theorem translate_apply (φ : PlaneL) (w : NoiseRecord) (A : NoiseSet) :
    translate φ w A = w A + ∫ z in A.carrier, φ z ∂volume := by
  rw [translate,ind,L2.inner_indicatorConstLp_one]

theorem measurable_translate (φ : PlaneL) : Measurable (translate φ) :=
  Measurable.of_eval fun A => (measurable_pi_apply A).add measurable_const

theorem finite_law {I : Type} [Fintype I] (A : I → NoiseSet) (b : I → ℝ) :
    P.map (fun ω => ∑ i, b i * W.value (A i) ω) =
      gaussianReal 0 (Tight.sq (∑ i, b i • ind (A i))) := by
  let e := Fintype.equivFin I
  obtain ⟨v,hv,he⟩ := W.gaussian _ (A ∘ e.symm) (b ∘ e.symm)
  rw [← ind_cov] at hv
  have hx : v = Tight.sq (∑ i, b i • ind (A i)) := by
    apply NNReal.eq
    rw [hv,← e.symm.sum_comp (fun i => b i • ind (A i))]
    rfl
  rw [hx] at he
  refine (congrArg (fun f => P.map f) ?_).trans he
  funext ω
  exact (e.symm.sum_comp (fun i => b i * W.value (A i) ω)).symm

theorem raw_grid_law : GridLaw P (Limit.white W) := by
  intro I _ p b
  have h (ω : Ω) (q : Block) : draw (Limit.white W ω) q = W.value (band q) ω := by
    rcases q with ⟨⟨k,c⟩,hc⟩
    unfold draw readBlock Limit.white
    dsimp only
    rw [coordinate_at _ _ hc,band_rect hc,inv_mul_cancel_left₀ (by positivity)]
  simp_rw [h]
  exact finite_law W (band ∘ p) b

/-- The closure is needed even when the representative of φ is given on
the whole plane. Only its restriction to positive times can affect the noise. -/
def directions : Submodule ℝ PlaneL :=
  (Submodule.span ℝ ((ind ∘ band) '' (univ : Set Block))).topologicalClosure

theorem ind_direction (A : NoiseSet) : ind A ∈ directions :=
  Submodule.topologicalClosure_mono
    (Submodule.span_mono (image_mono (subset_univ (withinTime A)))) (grid_dense A)

theorem projected_direction (φ : PlaneL) :
    ∃ (u : PlaneL) (c : ℝ), u ∈ directions ∧ (u = 0 ∨ ‖u‖ = 1) ∧
      ∀ A : NoiseSet, ⟪ind A,φ⟫ = ⟪ind A,u⟫ * c := by
  let K := directions
  have : CompleteSpace K := by unfold K directions; infer_instance
  let p := K.starProjection φ
  have hp : p ∈ K := K.starProjection_apply_mem φ
  have he (A : NoiseSet) : ⟪ind A,φ⟫ = ⟪ind A,p⟫ := by
    rw [real_inner_comm φ (ind A),real_inner_comm p (ind A)]
    exact sub_eq_zero.mp (by rw [← inner_sub_left]; exact Submodule.starProjection_inner_eq_zero (K:=K) φ _ (ind_direction A))
  by_cases h : p = 0
  · exact ⟨0,0,K.zero_mem,Or.inl rfl,fun A => by rw [he A,h]; simp⟩
  have hn := norm_ne_zero_iff.mpr h
  refine ⟨‖p‖⁻¹ • p,‖p‖,K.smul_mem _ hp,Or.inr ?_,fun A => ?_⟩
  · rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hn]
  · rw [he A,real_inner_smul_right]
    field_simp

section Residual
variable {R : Ω → ArrayR} (hr : Measurable R) (hl : GridLaw P R)
    {u : PlaneL} {Z : RandomL P}

def replaceLine (u : PlaneL) (Z : RandomL P) (z : Ω × ℝ) : NoiseRecord :=
  fun A => generatedWhite hr hl A z.1 - ⟪ind A,u⟫ * Z z.1 + ⟪ind A,u⟫ * z.2

theorem measurable_replaceLine (u : PlaneL) (Z : RandomL P) :
    Measurable (replaceLine hr hl u Z) := by
  apply Measurable.of_eval
  intro A
  exact (((Lp.stronglyMeasurable (generatedWhite hr hl A)).measurable.comp measurable_fst).sub
    (measurable_const.mul ((Lp.stronglyMeasurable Z).measurable.comp measurable_fst))).add
      (measurable_const.mul measurable_snd)

theorem split_sq (hu : u = 0 ∨ ‖u‖ = 1) (x : PlaneL) :
    Tight.sq (x - ⟪x,u⟫ • u) + (NNReal.mk (⟪x,u⟫^2) (sq_nonneg _)) = Tight.sq x := by
  apply NNReal.eq
  change ‖x - ⟪x,u⟫ • u‖^2 + ⟪x,u⟫^2 = ‖x‖^2
  rcases hu with h|h
  · simp [h]
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,h]
  ring

abbrev normal := gaussianReal 0 1

theorem fresh_sum (f : Ω → ℝ) (hf : Measurable f) (v : ℝ≥0)
    (h : P.map f = gaussianReal 0 v) (b : ℝ) :
    (P.prod normal).map (fun z => f z.1 + b * z.2) =
      gaussianReal 0 (v + (NNReal.mk (b^2) (sq_nonneg _))) := by
  let g := fun x : ℝ => b*x
  have hg : Measurable g := measurable_const.mul measurable_id
  have hf' : HasLaw (f ∘ Prod.fst) (gaussianReal 0 v) (P.prod normal) := by
    refine ⟨(hf.comp measurable_fst).aemeasurable,?_⟩
    rw [← Measure.map_map hf measurable_fst,Measure.map_fst_prod,measure_univ,one_smul,h]
  have hg' : HasLaw (g ∘ Prod.snd) (gaussianReal 0 (NNReal.mk (b^2) (sq_nonneg _))) (P.prod normal) := by
    refine ⟨(hg.comp measurable_snd).aemeasurable,?_⟩
    rw [← Measure.map_map hg measurable_snd,Measure.map_snd_prod,measure_univ,one_smul]
    simp [normal,g,gaussianReal_map_const_mul]
  exact (gaussianReal_add_gaussianReal_of_indepFun (indepFun_prod hf hg) hf' hg').trans
    (by rw [zero_add])

set_option maxHeartbeats 700000 in
theorem line_linear (hu : u = 0 ∨ ‖u‖ = 1) (hz : (u,Z) ∈ graphSpace hr hl)
    {I : Type} [Fintype I] (A : I → NoiseSet) (b : I → ℝ) :
    (P.prod normal).map (fun z => ∑ i, b i * replaceLine hr hl u Z z (A i)) =
      gaussianReal 0 (Tight.sq (∑ i, b i • ind (A i))) := by
  let y := ∑ i, b i • (ind (A i),generatedWhite hr hl (A i))
  have hy : y ∈ graphSpace hr hl :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (white_graph hr hl _)
  let d := ⟪y.1,u⟫
  let f := fun ω => (∑ i, b i * generatedWhite hr hl (A i) ω) - d * Z ω
  have hm : Measurable f :=
    (Finset.measurable_fun_sum _ fun i _ => measurable_const.mul
      (Lp.stronglyMeasurable (generatedWhite hr hl (A i))).measurable).sub
        (measurable_const.mul (Lp.stronglyMeasurable Z).measurable)
  have he : P.map f = gaussianReal 0 (Tight.sq (y.1 - d • u)) := by
    have h := (graphSpace hr hl).sub_mem hy ((graphSpace hr hl).smul_mem d hz)
    refine (Measure.map_congr ?_).trans (Tight.graph_law hr hl (z:=(y.1 - d • u,y.2 - d • Z)) h)
    change f =ᵐ[P] (⇑(y.2 - d • Z))
    have hs : ⇑y.2 =ᵐ[P] fun ω => ∑ i, b i * generatedWhite hr hl (A i) ω := by
      simp only [y,Prod.snd_sum,Prod.smul_snd]
      exact coe_lin (fun i => generatedWhite hr hl (A i)) b
    exact ((Lp.coeFn_sub _ _).trans (hs.sub (Lp.coeFn_smul d Z))).symm
  have h1 : y.1 = ∑ i, b i • ind (A i) := by simp only [y,Prod.fst_sum,Prod.smul_fst]
  have hd : d = ∑ i, b i * ⟪ind (A i),u⟫ := by
    simp only [d,h1,sum_inner,real_inner_smul_left]
  have h2 : (fun z => ∑ i, b i * replaceLine hr hl u Z z (A i)) =
      (fun z : Ω × ℝ => f z.1 + d * z.2) := by
    funext z
    simp only [f,replaceLine,hd,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2,fresh_sum f hm _ he]
  exact congrArg (gaussianReal 0) ((split_sq hu y.1).trans (congrArg Tight.sq h1))

theorem line_law (hu : u = 0 ∨ ‖u‖ = 1) (hz : (u,Z) ∈ graphSpace hr hl) :
    (P.prod normal).map (replaceLine hr hl u Z) = P.map (totalWhite W) := by
  let X := replaceLine hr hl u Z
  have hm := measurable_replaceLine hr hl u Z
  refine IsProjectiveLimit.unique (α := fun _ : NoiseSet => ℝ)
    (P := fun I => ((P.prod normal).map X).map I.restrict) (fun _ => rfl) ?_
  intro I
  dsimp only
  rw [Measure.map_map I.measurable_restrict (total_meas W),
      Measure.map_map I.measurable_restrict hm]
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,
    Measure.map_map L.continuous.measurable (I.measurable_restrict.comp (total_meas W)),
    Measure.map_map L.continuous.measurable (I.measurable_restrict.comp hm)]
  let b := Pi.basisFun ℝ (↥I)
  have he (v : ↥I → ℝ) : L v = ∑ i, L (b i) * v i := by
    calc
      _ = L (∑ i, v i • b i) := by rw [show (∑ i, v i • b i) = v by simpa [b] using b.sum_repr v]
      _ = _ := by simp [map_sum,mul_comm]
  rw [show ⇑L = (fun v : ↥I → ℝ => ∑ i, L (b i) * v i) from funext he]
  have eq := (finite_law W (fun i : I => i.val) (fun i => L (b i))).trans
    (line_linear hr hl hu hz (fun i : I => i.val) (fun i => L (b i))).symm
  exact congrArg (fun μ : Measure ℝ => charFun μ 1) eq

end Residual

theorem normal_add (c : ℝ) : QuasiMeasurePreserving (fun x => x+c) normal normal := by
  refine ⟨(measurable_id.add measurable_const).aemeasurable,?_⟩
  unfold normal
  rw [gaussianReal_map_add_const]
  exact (gaussianReal_absolutelyContinuous _ one_ne_zero).trans
    (gaussianReal_absolutelyContinuous' _ one_ne_zero)

/-- Genuine Cameron–Martin shift on all finite Borel observations, with
no quasi-invariance premise and no restriction to simple directions. -/
theorem record_CM (φ : PlaneL) :
    QuasiMeasurePreserving (translate φ) (P.map (totalWhite W)) (P.map (totalWhite W)) := by
  obtain ⟨u,c,hu,hn,he⟩ := projected_direction φ
  have hr := PathSpace.white_meas W
  have hl : GridLaw P (Limit.white W) := raw_grid_law W
  obtain ⟨Z,hz⟩ := extend_graph hr hl (S:=univ) (f:=u) hu
  let X := replaceLine hr hl u Z
  have hm : Measurable X := measurable_replaceLine hr hl u Z
  have hx : (P.prod normal).map X = P.map (totalWhite W) := line_law W hr hl hn hz
  let S := Prod.map (id : Ω → Ω) (fun x : ℝ => x+c)
  have hs : Measurable S := measurable_id.prodMap (measurable_id.add measurable_const)
  have hq : QuasiMeasurePreserving S (P.prod normal) (P.prod normal) :=
    (MeasurePreserving.id P).quasiMeasurePreserving.prodMap (normal_add c)
  have hcomm : translate φ ∘ X = X ∘ S := by
    funext z A
    simp only [Function.comp_apply,X,S,Prod.map,translate,replaceLine,he A,id]
    ring
  refine ⟨(measurable_translate φ).aemeasurable,?_⟩
  rw [← hx,Measure.map_map (measurable_translate φ) hm,hcomm,← Measure.map_map hm hs]
  exact hq.absolutelyContinuous.map hm

end DotCM

#print axioms DotCM.projected_direction
#print axioms DotCM.line_law
#print axioms DotCM.record_CM
