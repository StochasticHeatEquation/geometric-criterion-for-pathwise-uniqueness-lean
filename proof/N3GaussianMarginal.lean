import N1StableFinite
import Actual.GridLaw
import Mathlib.MeasureTheory.Constructions.Projective

open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SHEClosed.Conditional
open scoped NNReal ENNReal Topology RealInnerProductSpace
noncomputable section
namespace Group17.Noise
open SHEClosed.Actual SHEClosed.Actual.Limit SheTheorem Stable
open Group17.StableArray SHEClosed.Actual.Tight
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} (D : MarkedPRM a P F) (W : WhiteNoise P F)
    {k : ℕ} {c : Side}

def planeBox (p : Sheet c) : NoiseSet where
  carrier := Ioc (startQ p.1:ℝ) (stopQ p.1:ℝ) ×ˢ Ioc (p.1.2.1:ℝ) (p.1.2.2:ℝ)
  measurable := measurableSet_Ioc.prod measurableSet_Ioc
  nonnegTime _ h := (startQ p.1).coe_nonneg.trans h.1.1.le
  finiteVolume := by
    rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioc,Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

def gaussianFinite (hk : 0 < k) (c : Side) (ω : Ω) : Sheet c → ℝ :=
  fun i => sheetRead D (atomic a hk) i ω

def whiteArray (c : Side) (ω : Ω) : Sheet c → ℝ :=
  fun i => Real.sqrt 2 * W.value (planeBox i) ω

theorem gaussianFinite_meas [F.IsComplete P] (hk : 0 < k) (c : Side) :
    Measurable (gaussianFinite D hk c) :=
  Measurable.of_eval fun i => read_meas D (atomic a hk) (startQ i.1)
    (stopQ i.1) i.1.2.1 i.1.2.2

theorem whiteArray_meas (c : Side) : Measurable (whiteArray W c) :=
  Measurable.of_eval fun i => measurable_const.mul (W.measurable (planeBox i))

theorem gaussian_read_count (hk : 0 < k) (p : Sheet c) :
    ∀ᵐ ω ∂P, gaussianFinite D hk c ω p =
      (1/(k:ℝ)) * D.compensated (cyl a hk (planeBox p)) ω := by
  let A := cyl a hk (planeBox p)
  let g := integrand (atomic a hk) (startQ p.1) (stopQ p.1) p.1.2.1 p.1.2.2
  have he (ν : Measure Point) :
      (∫ z in {z : Point | z.1 ≤ stopQ p.1}, g z ∂ν) = 1/(k:ℝ) * ν.real A.carrier := by
    have h : g = A.carrier.indicator (fun _ => 1/(k:ℝ)) := by
      funext z
      have eqm : ((z.1:ℝ),z.2.1) ∈ (planeBox p).carrier ↔
          (z.1,z.2.1) ∈ Ioc (startQ p.1) (stopQ p.1) ×ˢ Ioc (p.1.2.1:ℝ) (p.1.2.2:ℝ) := by
        simp [planeBox]
      by_cases h1 : ((z.1:ℝ),z.2.1) ∈ (planeBox p).carrier <;>
        by_cases h2 : z.2.2 ∈ Ioi (threshold a k) <;>
        (simp only [mem_Ioi] at h2
         simp only [g,integrand,strip,weight,atomic,A,cyl,Tight.cylinder,indicator,mem_ofPred_eq,
           mem_Ioi,← eqm,h1,h2]; simp)
    rw [h,setIntegral_eq_integral_of_forall_compl_eq_zero,integral_indicator A.measurable,
      setIntegral_const,smul_eq_mul,mul_comm]
    intro z hz
    exact indicator_of_notMem (fun h : z ∈ A.carrier => hz (NNReal.coe_le_coe.mp h.1.1.2)) _
  filter_upwards [D.version A] with ω hw
  unfold gaussianFinite sheetRead
  rw [← read_eq]
  change (∫ z in {z : Point | z.1 ≤ stopQ p.1}, g z ∂D.N ω) -
    (∫ z in {z : Point | z.1 ≤ stopQ p.1}, g z ∂intensity a) = _
  rw [he,he,MarkedPRM.compensated,mul_sub,measureReal_def,hw,ENNReal.toReal_natCast]

variable {ι : Type} [Fintype ι] [DecidableEq ι] (hk : 0 < k)

theorem sheet_split (p : ι → Sheet c) (w : ι → ℝ) :
    (fun ω => ∑ i, w i * gaussianFinite D hk c ω (p i)) =ᵐ[P]
      (fun ω => ∑ s : ι → Bool, weightSum w s * (1/(k:ℝ)) *
        D.compensated (cyl a hk (piece (planeBox ∘ p) s)) ω) := by
  filter_upwards [ae_all_iff.mpr fun i => gaussian_read_count D hk (p i),
    ae_all_iff.mpr (compensate_split D hk (planeBox ∘ p))] with ω h h'
  have he (i) : gaussianFinite D hk c ω (p i) =
      1/(k:ℝ) * D.compensated (cyl a hk ((planeBox ∘ p) i)) ω := h i
  simp only [he,h',weightSum,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ =>
    by cases s i <;> simp [mul_assoc]

theorem sheet_cf (p : ι → Sheet c) (w : ι → ℝ) (t : ℝ) :
    charFun (P.map (fun ω => ∑ i, w i * gaussianFinite D hk c ω (p i))) t =
      ∏ s : ι → Bool, expTerm (weightSum w s) (volume.real (piece (planeBox ∘ p) s).carrier) t k := by
  let B := fun s => cyl a hk (piece (planeBox ∘ p) s)
  let g := fun s (n : ℕ) => weightSum w s * (1/(k:ℝ)) * (n - (intensity a).real (B s).carrier)
  let X := fun s => g s ∘ D.count (B s)
  have hg (s) : Measurable (g s) := .of_discrete
  have hm (s) : AEMeasurable (X s) P := ((hg s).comp (D.measurable _)).aemeasurable
  have hi : iIndepFun X P := (counts_indep D B (cyl_disjoint _ _ _)).comp g hg
  rw [Measure.map_congr (sheet_split D hk p w)]
  change charFun (P.map (fun ω => ∑ s, X s ω)) t = _
  rw [hi.charFun_map_fun_sum_eq_prod hm,Finset.prod_apply]
  exact Finset.prod_congr rfl fun s _ => atom_cf D hk (piece (planeBox ∘ p) s) (weightSum w s) t


omit [DecidableEq ι] in
theorem white_linear_cf (p : ι → Sheet c) (w : ι → ℝ) (t : ℝ) :
    charFun (P.map (fun ω => ∑ i, w i * whiteArray W c ω (p i))) t =
      Complex.exp (-((‖∑ i, w i • ind (planeBox (p i))‖^2:ℝ):ℂ) * (t:ℂ)^2) := by
  let e := Fintype.equivFin ι
  let A := planeBox ∘ p
  obtain ⟨v,hv,hl⟩ := W.gaussian _ (A ∘ e.symm) (w ∘ e.symm)
  have hcov : (v:ℝ) = ‖∑ i, w i • ind (A i)‖^2 := by
    rw [hv,ind_cov]
    simp only [Function.comp_apply]
    rw [← e.symm.sum_comp (fun i => ∑ j, w i * w j *
      volume.real ((A i).carrier ∩ (A j).carrier))]
    exact Finset.sum_congr rfl fun i _ => e.symm.sum_comp (fun j =>
      w (e.symm i) * w j * volume.real ((A (e.symm i)).carrier ∩ (A j).carrier))
  let X (ω : Ω) := ∑ i, w (e.symm i) * W.value (A (e.symm i)) ω
  have hX : AEMeasurable X P := (Finset.measurable_fun_sum _
    (fun i _ => measurable_const.mul (W.measurable _))).aemeasurable
  have he : (fun ω => ∑ i, w i * whiteArray W c ω (p i)) = fun ω => Real.sqrt 2 * X ω := by
    funext ω
    rw [← e.symm.sum_comp (fun i => w i * whiteArray W c ω (p i))]
    simp only [X,whiteArray,A,Function.comp_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  change P.map X = _ at hl
  rw [he,charFun_map_mul_comp hX,hl,charFun_gaussianReal]
  change _ = Complex.exp (-((‖∑ i, w i • ind (A i)‖^2:ℝ):ℂ) * (t:ℂ)^2)
  rw [← hcov]
  congr 1
  have hs : (Real.sqrt 2:ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  push_cast
  rw [mul_pow,hs]
  ring

variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} [∀ n, (Fn n).IsComplete (Pn n)]
    (B : ∀ n, MarkedPRM a (Pn n) (Fn n)) {j : ℕ → ℕ}
    (hp : ∀ n, 0 < j n) (hj : Tendsto j atTop atTop)

include hj in
theorem gaussian_linear (p : ι → Sheet c) (w : ι → ℝ) :
    TendstoInDistribution
      (fun n ω => ∑ i, w i * gaussianFinite (B n) (hp n) c ω (p i)) atTop
      (fun ω => ∑ i, w i * whiteArray W c ω (p i)) Pn P := by
  have hm (n) := gaussianFinite_meas (B n) (hp n) c
  have hw := whiteArray_meas W c
  apply TendstoInDistribution.of_tendsto_charFun
  · intro n
    exact (Finset.measurable_fun_sum _ fun i _ => measurable_const.mul
      ((measurable_pi_apply (p i)).comp (hm n))).aemeasurable
  · exact (Finset.measurable_fun_sum _ fun i _ => measurable_const.mul
      ((measurable_pi_apply (p i)).comp hw)).aemeasurable
  · intro t
    rw [white_linear_cf]
    refine ((prod_limit (planeBox ∘ p) w t).comp hj).congr' (.of_forall fun n => ?_)
    exact (sheet_cf (B n) (hp n) p w t).symm

include hj in
theorem gaussian_coordinate (p : Sheet c) :
    TendstoInDistribution (fun n ω => gaussianFinite (B n) (hp n) c ω p)
      atTop (fun ω => whiteArray W c ω p) Pn P := by
  simpa using gaussian_linear W B hp hj (fun _ : Unit => p) (fun _ => 1)

include hj in
theorem gaussian_limit_map (c : Side) (ν : ProbabilityMeasure (Sheet c → ℝ))
    (h : TendstoInDistribution (fun n => gaussianFinite (B n) (hp n) c)
      atTop id Pn (ν : Measure (Sheet c → ℝ))) : (ν : Measure _) = P.map (whiteArray W c) := by
  refine IsProjectiveLimit.unique (α := fun _ : Sheet c => ℝ)
    (P := fun I : Finset (Sheet c) => (ν : Measure (Sheet c → ℝ)).map I.restrict) (fun _ => rfl) ?_
  intro I
  classical
  rw [Measure.map_map I.measurable_restrict (whiteArray_meas W c)]
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,
    Measure.map_map L.continuous.measurable (I.measurable_restrict.comp (whiteArray_meas W c)),
    Measure.map_map L.continuous.measurable I.measurable_restrict]
  let b := Pi.basisFun ℝ (↥I)
  have he (X : ↥I → ℝ) : L X = ∑ i, L (b i) * X i := by
    calc
      _ = L (∑ i, X i • b i) := by rw [show (∑ i, X i • b i) = X by simpa [b] using b.sum_repr X]
      _ = _ := by simp [map_sum,mul_comm]
  rw [show ⇑L = (fun X : ↥I → ℝ => ∑ i, L (b i) * X i) from funext he]
  let f : (Sheet c → ℝ) → ℝ := fun X => ∑ i : I, L (b i) * X i.val
  have hf : Continuous f := by unfold f; fun_prop
  exact tendsto_nhds_unique
    ((gaussian_linear W B hp hj (fun i : I => i.val) (fun i => L (b i))).tendsto_charFun 1)
    ((h.continuous_comp hf).tendsto_charFun 1)

include hj in
theorem gaussian_noise_array_marginal (c : Side) :
    TendstoInDistribution (fun n => gaussianFinite (B n) (hp n) c) atTop
      (whiteArray W c) Pn P ∧ TightRV Pn (fun n => gaussianFinite (B n) (hp n) c) := by
  have ht : TightRV Pn (fun n => gaussianFinite (B n) (hp n) c) :=
    tight_countable fun i => tight_of_distribution (gaussian_coordinate W B hp hj i)
  have hm n := gaussianFinite_meas (B n) (hp n) c
  refine ⟨⟨fun n => (hm n).aemeasurable,(whiteArray_meas W c).aemeasurable,?_⟩,ht⟩
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  have hs : TightRV (fun n => Pn (φ n)) (fun n => gaussianFinite (B (φ n)) (hp (φ n)) c) := by
    intro ε hε
    obtain ⟨K,hK,hi⟩ := ht ε hε
    exact ⟨K,hK,fun n => hi (φ n)⟩
  obtain ⟨ν,ψ,hψ,hl⟩ := hs.subseq (fun n => hm (φ n))
  have he := gaussian_limit_map W (fun n => B (φ (ψ n))) (fun n => hp (φ (ψ n)))
    (hj.comp (hφ.comp hψ.tendsto_atTop)) c ν hl
  refine ⟨ψ,?_⟩
  have heq : ((ν:Measure _).map id).toProbabilityMeasure =
      (P.map (whiteArray W c)).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective (Measure.map_id.trans he)
  rw [← heq]
  exact hl.tendsto

end Group17.Noise
#print axioms Group17.Noise.gaussian_read_count
#print axioms Group17.Noise.gaussian_linear
#print axioms Group17.Noise.gaussian_limit_map
#print axioms Group17.Noise.gaussian_noise_array_marginal
