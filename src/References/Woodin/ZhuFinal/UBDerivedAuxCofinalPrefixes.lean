import UBDerivedAuxHitRead
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W E : Structure.{0}} (ZW : W.Models ZF) (ZE : E.Models ZF)
local_alias "KW" => ZF.modelsKP ZW
local_alias "J" => kp_pair_l KW
local_alias "KE" => ZF.modelsKP ZE
local_alias "I" => kp_pair_l KE
set_option maxHeartbeats 3000000

include ZW in
theorem vp_product_length_dense {ω A A₀ P L n : W.Domain}
    (hw : W.IsOmega ω) (fa : W.IsSetFunctionFromTo J A ω A₀) (prod : Fp_product_d ZW ω A P L) (hn : W.mem n ω) :
    ∃ D,Dense_set_d W P L P D∧∀ p,W.mem p D↔W.mem p P∧∃ m,W.mem m ω∧W.MemberSubset n m∧Fp_at_d J ω A m p := by
  let ρ : Env W 3 := ⟨fun i=>[ω,A,n].get i,fun _=>n⟩
  let φ : UnarySchema 3 := {code:=closedₛ set[4] ⟪∃ m ∈ ⌜(.bound 1 : Term 4)⌝ₛ,
    ⌜(.bound 3 : Term 4)⌝ₛ ⊆ m ∧ ⌜fp_at_m (𝒞:=kpair_convention_l)⌝ₚ(⌜(.bound 1 : Term 4)⌝ₛ,⌜(.bound 2 : Term 4)⌝ₛ,m,⌜(.bound 0 : Term 4)⌝ₛ)⟫}
  have sat p : φ.denote ρ p↔∃ m,W.mem m ω∧W.MemberSubset n m∧Fp_at_d J ω A m p := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,Formula.satisfies_subset_iff,
      fp_at_sat_l J ZW.1,Definitional.Term.eval_weaken]
    rfl
  obtain ⟨D,dr⟩ := ZF.separation_exists_d ZW φ ρ P
  have rd p := (dr p).trans (and_congr_right fun _=>sat p)
  refine ⟨D,⟨fun p hp=>⟨((rd p).mp hp).1,fun eq=>KP.mem_irrefl_d KW P (eq ▸ ((rd p).mp hp).1)⟩,?_⟩,rd⟩
  intro p hp pne
  obtain ⟨m,hm,fp⟩ := (prod.conditions p).mp hp
  rcases (hw.isOrdinal KW).wellOrder.linear.compare n hn m hm with eq|nm|mn
  · exact ⟨p,below_refl_l (prod.order_l ZW) hp pne,(rd p).mpr ⟨hp,m,hm,fun i hi=>(eq i).mp hi,fp⟩⟩
  · exact ⟨p,below_refl_l (prod.order_l ZW) hp pne,(rd p).mpr ⟨hp,m,hm,((hw.isOrdinal KW).mem hm).transitive.memberSubset nm,fp⟩⟩
  · obtain ⟨q,fq,_,qp⟩ := fp.pad_l ZW hw hn fa (((hw.isOrdinal KW).mem hn).transitive.memberSubset mn)
    have qP := (prod.conditions q).mpr ⟨n,hn,fq⟩
    exact ⟨q,⟨qP,fun eq=>KP.mem_irrefl_d KW P (eq ▸ qP),(prod.order q p).mpr ⟨qP,hp,qp⟩⟩,
      (rd q).mpr ⟨qP,n,hn,fun _ h=>h,fq⟩⟩

include ZW ZE in
/-- Every finite standard-in-the-model prefix length is dominated
by the length of some original accepted auxiliary state. -/
theorem vp_aux_cofinal_prefix (j : FullMap W E) {ω A A₀ P L F B n : W.Domain} {G : E.Domain→Prop} {Q : E.Domain}
    (hw : W.IsOmega ω) (fa : W.IsSetFunctionFromTo J A ω A₀) (prod : Fp_product_d ZW ω A P L) (hn : W.mem n ω)
    (table : W.IsSetFunctionFromTo J F ω B) (rows : ∀ n t,Entry_d W n t F→VpPrefixRow ZW ω A n t)
    (qs : ∀ p,E.mem p Q↔VpAuxState (j.map ω) (j.map F) p) (proper : ∀ p,G p→E.mem p Q)
    (gen : Generic_d W P L P (VpAuxUnion ZW j P G)) :
    ∃ z m H C S,G z∧W.mem m ω∧W.MemberSubset n m∧KPair_d E z (j.map m) H∧Fp_prefix_d ZW ω A m C S∧
      E.MemberSubset H (j.map C)∧Generic_d W C S C (fun q=>E.mem (j.map q) H) := by
  obtain ⟨D,dense,rd⟩ := vp_product_length_dense ZW hw fa prod hn
  obtain ⟨p,gp⟩ := gen.inhabited
  obtain ⟨a,ga,aD⟩ := gen.meets p gp D (fun q hq=>dense.2 q hq.1 hq.2.1)
  obtain ⟨aP,l,hl,nl,fp⟩ := (rd a).mp aD
  obtain ⟨_,z,m₀,H,q,gz,pair,qh,qa⟩ := ga
  obtain ⟨m,H',C,S,hm,pt,stage,hs,gg⟩ := (vp_aux_state_read ZW ZE j prod table rows).mp ((qs z).mp (proper z gz))
  obtain ⟨_,rfl⟩ := kpair_injective_l E pair pt
  have qC := j.mem.mp (hs _ qh)
  have lm := qa.domain_l J ((stage.conditions q).mp qC) fp
  exact ⟨z,m,H,C,S,gz,hm,fun i hi=>lm i (nl i hi),pt,stage,hs,gg⟩

include ZW ZE in
/-- The projection of the full union onto any finite prefix is
already a literal actual set of the original Prikry extension E.
Shrink an accepted larger prefix and compare two genuine generics. -/
theorem vp_aux_prefix_descends (j : FullMap W E) {ω A A₀ P L F B n C S : W.Domain} {G : E.Domain→Prop} {Q : E.Domain}
    (hw : W.IsOmega ω) (fa : W.IsSetFunctionFromTo J A ω A₀) (prod : Fp_product_d ZW ω A P L)
    (hn : W.mem n ω) (stage : Fp_prefix_d ZW ω A n C S)
    (table : W.IsSetFunctionFromTo J F ω B) (rows : ∀ n t,Entry_d W n t F→VpPrefixRow ZW ω A n t)
    (qs : ∀ p,E.mem p Q↔VpAuxState (j.map ω) (j.map F) p) (proper : ∀ p,G p→E.mem p Q)
    (gen : Generic_d W P L P (VpAuxUnion ZW j P G)) :
    ∃ H₀,E.MemberSubset H₀ (j.map C)∧∀ p,E.mem (j.map p) H₀↔Fp_project_d J C (VpAuxUnion ZW j P G) p := by
  obtain ⟨z,m,H,C',S',gz,hm,nm,pt,long,hs,gg⟩ := vp_aux_cofinal_prefix ZW ZE j hw fa prod hn table rows qs proper gen
  let ρ : Env E 1 := ⟨fun _=>H,fun _=>H⟩
  let φ : UnarySchema 1 := {code:=closedₛ Formula.existsMem (.bound 1) (fp_le_m (𝒞:=kpair_convention_l) .newest (.bound 1))}
  have sat p : φ.denote ρ p↔∃ q,E.mem q H∧Fp_le_d I q p := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,fp_le_sat_l I]
    rfl
  obtain ⟨H₀,hr⟩ := ZF.separation_exists_d ZE φ ρ (j.map C)
  have rd p := (hr p).trans (and_congr_right fun _=>sat p)
  have read p : E.mem (j.map p) H₀↔Fp_project_d J C (fun q=>E.mem (j.map q) H) p := by
    constructor
    · rintro h
      obtain ⟨pC,q,qh,qp⟩ := (rd _).mp h
      obtain ⟨q',_,rfl⟩ := (j.full C' q).mp (hs q qh)
      exact ⟨j.mem.mp pC,q',qh,(vp_fp_le_image ZW ZE j).mpr qp⟩
    · rintro ⟨pC,q,qh,qp⟩
      exact (rd _).mpr ⟨j.mem.mpr pC,j.map q,qh,(vp_fp_le_image ZW ZE j).mp qp⟩
  have Psmall := stage.project_generic_l ZW long nm gg
  have Pfull := prod.project_generic_l ZW hw hn fa stage gen
  have inc p (pH : Fp_project_d J C (fun q=>E.mem (j.map q) H) p) : Fp_project_d J C (VpAuxUnion ZW j P G) p := by
    obtain ⟨pC,q,qh,qp⟩ := pH
    exact ⟨pC,q,⟨(prod.conditions q).mpr ⟨m,hm,(long.conditions q).mp (gg.proper q qh).1⟩,z,m,H,q,gz,pt,qh,Fp_le_d.refl_l J q⟩,qp⟩
  refine ⟨H₀,fun p hp=>((rd p).mp hp).1,fun p=>(read p).trans ⟨inc p,fun hp=>?_⟩⟩
  apply (Psmall.mem_iff_compatible_l ZW (stage.order_l ZW) (Pfull.proper p hp).1).mpr
  intro q hq
  obtain ⟨r,hr,rq,rp⟩ := Pfull.directed q p (inc q hq) hp
  exact ⟨r,⟨(Pfull.proper r hr).1,(Pfull.proper r hr).2,rq⟩,rp⟩

#print axioms vp_product_length_dense
#print axioms vp_aux_cofinal_prefix
#print axioms vp_aux_prefix_descends
end UltimateL.HODSeat.RelativeDegree.Vopenka
