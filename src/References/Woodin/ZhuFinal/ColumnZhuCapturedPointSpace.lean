import ColumnZhuCapturedMeet

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M : Structure.{0}}
set_option maxHeartbeats 3000000

set_predicate ZhuFseqWindow / zhu_fseq_window_m (w U V S) in M satisfies zhu_fseq_window_read :=
  ⟪(∀ s ∈ S, s ∈ V ∧ ∃ n ∈ w, fn0_sat_l(n,U,s)) ∧
    (∀ s ∈ V, (∃ n ∈ w, fn0_sat_l(n,U,s)) → s ∈ S)⟫

theorem zhu_fseq_window_delta {n} (w U V S : Term n) :
    (zhu_fseq_window_m w U V S).IsDelta0 :=
  .conj (.forallMem _ (.conj (.mem ..) (.existsMem _ (fn0_delta_l ..))))
    (.forallMem _ (.imp (.existsMem _ (fn0_delta_l ..)) (.mem ..)))

set_predicate ZhuCountWindow / zhu_count_window_m (w U V D) in M satisfies zhu_count_window_read :=
  ⟪(∀ z ∈ D, z ∈ V ∧ z ⊆ U ∧ ∃ f ∈ V, fn0_sat_l(z,w,f) ∧ sc_index_sat_l(w,z,f)) ∧
    (∀ z ∈ V, z ⊆ U ∧ (∃ f ∈ V, fn0_sat_l(z,w,f) ∧ sc_index_sat_l(w,z,f)) → z ∈ D)⟫

theorem zhu_count_window_delta {n} (w U V D : Term n) :
    (zhu_count_window_m w U V D).IsDelta0 := by
  exact .conj (.forallMem _ (.conj (.mem ..) (.conj (.atom ..)
    (.existsMem _ (.conj (fn0_delta_l ..) (sc_index_delta_l ..))))))
    (.forallMem _ (.imp (.conj (.atom ..) (.existsMem _ (.conj (fn0_delta_l ..) (sc_index_delta_l ..)))) (.mem ..)))

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include CM in
theorem zhu_window_function_graph {δ V A B f : M.Domain}
    (lim : M.IsLimitOrdinal δ) (rank : V_d I δ V) (aV : M.mem A V) (bV : M.mem B V)
    (fn : Fn0_d A B f) : M.mem f V := by
  obtain ⟨P,prod⟩ := ZF.exists_cartesianProduct Z I A B
  exact v_subset_mem_l I rank (ZF.v_product_mem_l I Z rank lim aV bV prod)
    (fun p hp => (prod p).mpr (fn.1 p hp))

/-- In the actual capture hull, the complete finite sequence space and
complete countable-point space of a bounded support are genuine.
Reflection uses only bounded windows with true rank closure of all
possible witness functions, not a smaller candidate space. -/
theorem zhu_captured_point_space
    {w H c R X d T δ V U : M.Domain}
    (hw : M.IsOmega w) (hH : M.TransitiveSet H)
    (model : Smem_d I c H R)
    (sub : Ssub_d I c d H R X T) (elem : Selem_d I w c d)
    (wX : M.mem w X) (uX : M.mem U X) (vX : M.mem V X)
    (lim : M.IsLimitOrdinal δ) (rank : V_d I δ V)
    (wV : M.mem w V) (uV : M.mem U V) :
    ∃ S D, M.mem S X ∧ M.mem D X ∧ M.mem D V ∧
      Fseq_space_d I w U S ∧
      (∀ x,M.mem x D ↔ M.MemberSubset x U ∧ M.CardinalLessOrEqual I x w) := by
  have vH : M.MemberSubset V H := hH V (sub.subset V vX)
  have tr := v_transitive_l I rank
  have sq (s n : M.Domain) (nw : M.mem n w) (fn : Fn0_d n U s) : M.mem s V :=
    zhu_window_function_graph CM lim rank (tr w wV n nw) uV fn
  obtain ⟨S,space⟩ := ZF.fseq_space_exists_l I Z hw U
  have sV := ZF.v_fseq_mem_l I Z rank lim hw wV uV space
  have win : ZhuFseqWindow w U V S := by
    constructor
    · intro s ss
      obtain ⟨n,nw,fn⟩ := (space s).mp ss
      have fn' := fn0_of_function_l (ZF.modelsKP Z) fn
      exact ⟨sq s n nw fn',n,nw,fn'⟩
    · intro s _ ⟨n,nw,fn⟩
      exact (space s).mpr ⟨n,nw,fn0_function_l (ZF.modelsKP Z) fn⟩
  let ρ : Env M 3 := ⟨fun i=>[w,U,V].get i,fun _=>w⟩
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ zhu_fseq_window_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ zhu_fseq_window_delta .. }
  have rd x : φ.toUnarySchema.denote ρ x ↔ ZhuFseqWindow w U V x := by
    simp only [φ,schema_eval,zhu_fseq_window_read Z.1]
    rfl
  obtain ⟨S',sX,ss⟩ := mh_delta_witness_l I Z hw hH model sub elem φ ρ
    (Fin.cases wX (Fin.cases uX (Fin.cases vX (fun i=>Fin.elim0 i)))) (vH S sV) ((rd S).mpr win)
  obtain ⟨ws₁,ws₂⟩ := (rd S').mp ss
  have sp : Fseq_space_d I w U S' := by
    intro s
    constructor
    · intro hs
      obtain ⟨_,n,nw,fn⟩ := ws₁ s hs
      exact ⟨n,nw,fn0_function_l (ZF.modelsKP Z) fn⟩
    · rintro ⟨n,nw,fn⟩
      let q := fn0_of_function_l (ZF.modelsKP Z) fn
      exact ws₂ s (sq s n nw q) ⟨n,nw,q⟩
  obtain ⟨P,pow⟩ := ZF.exists_powerSet Z U
  obtainₛ D,sep := ⟪z ∈ P | st_card_le(z,w)⟫ using I
  have dom z : M.mem z D ↔ M.MemberSubset z U ∧ M.CardinalLessOrEqual I z w :=
    (sep z).trans (and_congr (pow z) Iff.rfl)
  have dV := v_subset_mem_l I rank (v_power_mem_l I rank lim uV pow) (fun z hz=>((sep z).mp hz).1)
  have point z (zs : M.MemberSubset z U) (count : M.CardinalLessOrEqual I z w) :
      ∃ f,M.mem f V ∧ Fn0_d z w f ∧ Sc_index_d w z f := by
    obtain ⟨f,fi⟩ := count
    have fn := fn0_of_function_l (ZF.modelsKP Z) fi.1
    exact ⟨f,zhu_window_function_graph CM lim rank (v_subset_mem_l I rank uV zs) wV fn,fn,
      Sc_index_d.of_injection_l (ZF.modelsKP Z) (hw.isOrdinal (ZF.modelsKP Z)) fi⟩
  have back z {z_dummy : M.Domain} (fn : Fn0_d z w z_dummy) (ix : Sc_index_d w z z_dummy) :
      M.CardinalLessOrEqual I z w :=
    ⟨z_dummy,fn0_function_l (ZF.modelsKP Z) fn,
      fun a b i ai bi=>ix.injective a (fn.bound_l ai).1 b (fn.bound_l bi).1 i (fn.bound_l ai).2 ai bi⟩
  have cw : ZhuCountWindow w U V D := by
    constructor
    · intro z zd
      obtain ⟨zs,ct⟩ := (dom z).mp zd
      exact ⟨v_subset_mem_l I rank uV zs,zs,point z zs ct⟩
    · rintro z _ ⟨zs,f,_,fn,ix⟩
      exact (dom z).mpr ⟨zs,back z fn ix⟩
  let ψ : Delta0UnarySchema 3 := {
    code := closedₛ zhu_count_window_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ zhu_count_window_delta .. }
  have rdD x : ψ.toUnarySchema.denote ρ x ↔ ZhuCountWindow w U V x := by
    simp only [ψ,schema_eval,zhu_count_window_read Z.1 (ZF.modelsKP Z)]
    rfl
  obtain ⟨D',dX,dd⟩ := mh_delta_witness_l I Z hw hH model sub elem ψ ρ
    (Fin.cases wX (Fin.cases uX (Fin.cases vX (fun i=>Fin.elim0 i)))) (vH D dV) ((rdD D).mpr cw)
  obtain ⟨wd₁,wd₂⟩ := (rdD D').mp dd
  have exactD z : M.mem z D' ↔ M.MemberSubset z U ∧ M.CardinalLessOrEqual I z w := by
    constructor
    · intro zd
      obtain ⟨_,zs,f,_,fn,ix⟩ := wd₁ z zd
      exact ⟨zs,back z fn ix⟩
    · rintro ⟨zs,ct⟩
      exact wd₂ z (v_subset_mem_l I rank uV zs) ⟨zs,point z zs ct⟩
  exact ⟨S',D',sX,dX,v_subset_mem_l I rank (v_power_mem_l I rank lim uV pow)
    (fun z hz=>(pow z).mpr ((exactD z).mp hz).1),sp,exactD⟩

#print axioms zhu_captured_point_space
end UltimateL.RouteCol
