import L13Split

/- Commutation with bounded deterministic operators and stability of
   strong limits of arbitrary elementary grids. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace AnyRank.Stability
namespace AnyRank.Refinement
open AnyRank.Coordinate (inc term term_ae past_inner terms_inner)
open OrderChain.Rank (H)
set_option maxHeartbeats 800000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
   [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
   {R : Profile} {s t a b r q : ℝ≥0} (W : Driver P F R)
   {x y : Ω → H}

variable {c d : Fin R.width → Time P} {V U : Random P}

def Closed (W : Driver P F R) (s t : ℝ≥0) (c : Fin R.width → Time P)
    (V : Random P) : Prop :=
  ∃ p : ℕ → Sample R P F s t, (∀ i, Tendsto (fun n => input (p n) i) atTop (𝓝 (c i))) ∧
    Tendsto (fun n => value (p n) W) atTop (𝓝 V)

def applyTime (S : H →L[ℝ] H) : Time P →L[ℝ] Time P :=
  (S.compLpL 2 P).compLpL 2 volume

def transport (S : H →L[ℝ] H) (p : Sample R P F s t) : Sample R P F s t where
  N := p.N
  time := p.time
  mono := p.mono
  first := p.first
  last := p.last
  b j i ω := S (p.b j i ω)
  adapted j i := S.continuous.measurable.comp (p.adapted j i)
  mem j i := by
    refine (S.comp_memLp ((p.mem j i).toLp _)).ae_eq ?_
    filter_upwards [(p.mem j i).coeFn_toLp] with ω hω
    rw [Function.comp_apply,hω]

lemma transport_input (S : H →L[ℝ] H) (p : Sample R P F s t) (i : Fin R.width) :
    input (transport S p) i = applyTime S (input p i) := by
  apply Lp.ext
  filter_upwards [input_evaluate (transport S p) i,input_evaluate p i,
    (S.compLpL 2 P).coeFn_compLp (input p i)] with z h₁ h₂ h₃
  change _ = ((S.compLpL 2 P).compLp (input p i)) z
  rw [h₁,h₃,h₂,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : z ∈ Ioc (p.time j:ℝ) (p.time (j+1):ℝ)
  · rw [indicator_of_mem (show z ∈ Ioc ((transport S p).time j:ℝ)
      ((transport S p).time (j+1):ℝ) from hj),indicator_of_mem hj]
    apply Lp.ext
    filter_upwards [((transport S p).mem j i).coeFn_toLp,
      S.coeFn_compLp ((p.mem j i).toLp _),(p.mem j i).coeFn_toLp] with ω hx hy hz
    change _ = S.compLp ((p.mem j i).toLp _) ω
    rw [hx,hy,hz]
    rfl
  simp only [transport,indicator_of_notMem hj,map_zero]

lemma transport_value (S : H →L[ℝ] H) (p : Sample R P F s t) :
    value (transport S p) W = S.compLpL 2 P (value p W) := by
  apply Lp.ext
  filter_upwards [read (transport S p) W,read p W,S.coeFn_compLp (value p W)] with ω h₁ h₂ h₃
  change _ = S.compLp (value p W) ω
  rw [h₁,h₃,h₂]
  simp only [transport,map_sum,map_smul]

variable {W}
lemma Ito.closed (h : Ito R W s t c x) : Closed W s t c (h.mem.toLp _) := h.approx

lemma Closed.map (h : Closed W s t c V) (S : H →L[ℝ] H) :
    Closed W s t (fun i => applyTime S (c i)) (S.compLpL 2 P V) := by
  obtain ⟨p,hp,hv⟩ := h
  refine ⟨fun n => transport S (p n),?_,?_⟩
  · intro i
    simp_rw [transport_input]
    exact ((applyTime S).continuous.tendsto _).comp (hp i)
  simp_rw [transport_value]
  exact ((S.compLpL 2 P).continuous.tendsto _).comp hv

theorem Closed.inner (h : Closed W s t c V) (g : Closed W a b d U) :
    ⟪V,U⟫ = ∑ i, ⟪c i,d i⟫ := by
  obtain ⟨p,hp,hv⟩ := h
  obtain ⟨q,hq,hu⟩ := g
  have he := hv.inner (𝕜:=ℝ) hu
  simp_rw [cross_value] at he
  exact tendsto_nhds_unique he (tendsto_finsetSum _ fun i _ => (hp i).inner (hq i))

theorem Closed.distance (h : Closed W s t c V) (g : Closed W a b d U) :
    dist V U ^ 2 = ∑ i, dist (c i) (d i) ^ 2 := by
  simp only [dist_eq_norm,norm_sub_sq_real]
  simp only [← real_inner_self_eq_norm_sq,
    h.inner h,g.inner g,h.inner g,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.mul_sum]

theorem Closed.limit (h : Closed W s t c V) {A B : ℕ → ℝ≥0}
    {u : ℕ → Random P} {f : ℕ → Fin R.width → Time P}
    (hu : ∀ n, Closed W (A n) (B n) (f n) (u n))
    (hf : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (c i))) : Tendsto u atTop (𝓝 V) := by
  have he : Tendsto (fun n => dist (u n) V ^ 2) atTop (𝓝 0) := by
    simp_rw [fun n => (hu n).distance h]
    have hx : Tendsto (fun n => ∑ i, dist (f n i) (c i) ^ 2) atTop
        (𝓝 (∑ i, dist (c i) (c i) ^ 2)) :=
      tendsto_finsetSum _ fun i _ => ((hf i).dist tendsto_const_nhds).pow 2
    simpa using hx
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Function.comp_def,Real.sqrt_sq (dist_nonneg),Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp he

lemma closed_sample (W : Driver P F R) (p : Sample R P F s t) :
    Closed W s t (input p) (value p W) :=
  ⟨fun _ => p, fun _ => tendsto_const_nhds,tendsto_const_nhds⟩

theorem Closed.tail (h : Closed W 0 t c V) (hs : s ≤ t)
    (g : Closed W 0 s (fun i => part (Iic (s:ℝ)) measurableSet_Iic (c i)) U) :
    Closed W s t (fun i => part (Ioi (s:ℝ)) measurableSet_Ioi (c i)) (V-U) := by
  obtain ⟨p,hp,hv⟩ := h
  refine ⟨fun n => suffix (p n) hs,?_,?_⟩
  · intro i
    simp_rw [suffix_input]
    exact ((part_cont measurableSet_Ioi).tendsto _).comp (hp i)
  have hh : Tendsto (fun n => value (firstPart (p n) hs) W) atTop (𝓝 U) := by
    refine g.limit (fun n => closed_sample W (firstPart (p n) hs)) ?_
    intro i
    simp_rw [firstPart_input]
    exact ((part_cont measurableSet_Iic).tendsto _).comp (hp i)
  refine (hv.sub hh).congr' (Eventually.of_forall fun n => ?_)
  rw [value_split W (p n) hs,add_sub_cancel_left]

lemma Closed.ito (h : Closed W s t c V) (hx : Measurable[F t] x) (he : ⇑V =ᵐ[P] x) :
    Ito R W s t c x := by
  have hm := (Lp.memLp V).ae_eq he
  refine ⟨hx,hm,?_⟩
  have hh : hm.toLp _ = V := Lp.ext (hm.coeFn_toLp.trans he.symm)
  rw [hh]
  exact h

end AnyRank.Refinement
#print axioms AnyRank.Refinement.Closed.tail
#print axioms AnyRank.Refinement.Closed.map
#print axioms AnyRank.Refinement.Closed.limit
