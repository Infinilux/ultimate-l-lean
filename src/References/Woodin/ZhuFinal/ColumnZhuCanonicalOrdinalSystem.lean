import ColumnZhuCanonicalQuotientSystem
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 5000000

/-- One genuine nonmaximal-code system with a unique actual native
packet. The stronger seed and selected positive degree witnesses
have no effect on its seven output fields. -/
theorem vp_canonical_ordinal_system {w R θ o S P A t0 t1 t2 t3 t4 t5 : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (theta : Theta J R θ)
    (empty : ∀ z,¬ M.mem z o)
    (tags : VpSixTags w t0 t1 t2 t3 t4 t5)
    (sord : ∀ a,M.mem a S → M.IsOrdinal a) (pord : ∀ a,M.mem a P → M.IsOrdinal a)
    (no : ¬ ∃ c,M.mem c R ∧ ∀ x,M.mem x R → RelLe (M:=M) o c x → RelativeIncl (M:=M) R P S x)
    (sub : M.MemberSubset A R) (non : ∃ y,M.mem y A)
    (φ : Formula 1 2) (closed : φ.FreeClosed)
    (pay : ∀ y,M.mem y R → (M.mem y A ↔
      Formula.satisfies (⟨fun i=>[S,y].get i,fun _=>S⟩ : Env M 2) (vpPay_m φ))) :
    ∃ δ C B L z E T,VpCanonOrdinalPacket Z w R S A t0 t1 t2 t3 t4 t5 δ C B L z E T ∧
      M.IsOrdinal δ ∧ M.mem δ θ ∧ M.mem z δ ∧
      (∀ q k,Rd_entry_d q k T → ∃ n m,M.mem n w ∧ M.mem m w ∧ KPair_d M k n m) ∧
      ∀ H σ,Fseq_space_d J w δ H → M.IsSetFunctionFromTo J σ H δ →
        ∀ y,M.mem y A → ∃ P' e,M.MemberSubset P' δ ∧ M.IsSetFunctionFromTo J e w P' ∧
          M.IsSetSurjectiveOnto J e w P' ∧
          (∀ h,M.mem h H → ∀ q,Rd_entry_d h q σ →
            (∀ t,VpRange h t → M.mem t P') → M.mem q P') ∧
          VpGameGood R A C B L z E T P' ∧ VpGameOutput C B L z E T P' y := by
  obtain ⟨D,U,B₀,F,V,X,Q,L₀,δ,f,Good,canon,δθ,cut,gu,counted⟩ :=
    vp_canonical_cut_exists Z real ad dc theta empty sord pord no
  obtain ⟨space,law,ff,br,fr,range,secs,quo,orderLaw,well,fc,ran⟩ := canon
  have otp : M.IsWellOrderType J L₀ Q δ := ⟨f,fc,ran⟩
  have fb : M.IsSetBijectionFromTo J f Q δ := by
    refine ⟨⟨⟨fc.1,fc.2.1,fun i hi => ?_⟩,fc.isSetInjective Z J well⟩,fun a aa=>?_⟩
    · obtain ⟨v,iv⟩ := (fc.2.1 i).mp hi
      exact ⟨v,(ran v).mpr ⟨i,iv⟩,iv⟩
    · obtain ⟨i,ia⟩ := (ran a).mp aa
      exact ⟨i,(fc.2.1 i).mpr ⟨a,ia⟩,ia⟩
  have oδ := otp.isOrdinal Z J well
  have ultra := relative_martin_maximal Z real ad space law
  have cc := relative_martin_complete Z real dc space law
  obtain ⟨y0,y0A⟩ := non
  obtain ⟨C₀,c₀u,c₀law⟩ := vp_degree_contains_real_large Z space law (sub y0 y0A)
  obtain ⟨Good',good'u,good'G,good'C⟩ := ultra.1.2.2.2 Good C₀ gu c₀u
  obtain ⟨I,C₁,cf,C₂,cg⟩ := vp_relative_code_graph Z space real sub sord φ closed pay
  have cfCanon := vp_canon_cf_read Z cg
  have oz := Structure.IsOrdinal.of_no_members empty
  have zero d a (da : Rd_entry_d d a F) : M.mem o a := by
    obtain ⟨oa,t,ta⟩ := vp_relative_cut_ordinal Z cut da
    rcases KP.ordinal_trichotomy_l K oz (oa.mem ta) with eq|lt|gt
    · exact eq.symm ▸ ta
    · exact oa.transitive t ta o lt
    · exact (empty t gt).elim
  obtain ⟨d,dd⟩ := ultra.2.1 D ultra.1.2.1
  obtain ⟨a,aB,da⟩ := cut.1.2.2 d dd
  have zV := (range o).mpr ⟨a,aB,zero d a da⟩
  have payload d h (dg : M.mem d Good') (dh : Rd_entry_d d h F) :
      ∃ a b l z E T,VpPortableCode w R A cf d h a b l z E T :=
    vp_local_portable_code Z real sub sord φ closed pay space cut cg dh
      ⟨y0,y0A,((c₀law d).mp (good'C d dg)).2⟩
  obtain ⟨Kd,Ks,G,k0,C,B,L,z,E,T,rows,kp,fields,bottom,zQ,digitBound,sys⟩ :=
    vp_actual_canonical_quotient_system Z real.1 dc tags ultra cc secs cut.1 range
      (fun d a da=>(vp_relative_cut_ordinal Z cut da).1) zero oz zV quo cg.2.1 good'u
      (fun d a dg da=>counted d a (good'G d dg) da) payload
  obtain ⟨C',B',L',z',E',T',canonFields,rel,pull⟩ :=
    vp_canon_ordinal_fields Z fb fields zQ bottom
  have canon' : VpCanonicalCut Z R S D U B₀ F V X Q L₀ δ f :=
    ⟨space,law,ff,br,fr,range,secs,quo,orderLaw,well,fc,ran⟩
  have z'δ := fb.1.1.output_mem_of_pairMember rel.zero
  obtain ⟨H,Hf⟩ := ZF.fseq_space_exists_l J Z real.1 Q
  have digitBound' r k (rk : Rd_entry_d r k T') : ∃ n m,M.mem n w ∧ M.mem m w ∧ KPair_d M k n m := by
    obtain ⟨q,_,qk⟩ := pull r k rk
    exact digitBound q k qk
  refine ⟨δ,C',B',L',z',E',T',⟨D,U,B₀,F,V,X,Q,L₀,f,I,cf,Kd,Ks,G,k0,canon',cfCanon,rows,kp,canonFields⟩,
    oδ,δθ,z'δ,digitBound',fun H' σ' H'f σ'f y ya=>?_⟩
  obtain ⟨g,σ,gb,gr,σf,align⟩ := vp_strategy_conjugate Z real.1 fb Hf H'f σ'f
  obtain ⟨A₀,a₀u,a₀law⟩ := vp_degree_contains_real_large Z space law (sub y ya)
  obtain ⟨d,P₀,e,da₀,ps,ef,eo,cl,good,complete⟩ := sys H σ Hf σf A₀ a₀u
  obtain ⟨P',e',ps',e'f,e'o,range',cl'⟩ :=
    vp_relabel_closed_range Z real.1 fb gb Hf gr σf align ps ef eo cl
  have decode y := vp_relabel_output_equiv Z (y:=y) fb rel ps ps' range'
  exact ⟨P',e',ps',e'f,e'o,cl',fun y yr out=>
    good y yr ((decode y).mpr out),(decode y).mp (complete y ya ((a₀law d).mp da₀).2)⟩

#print axioms vp_canonical_ordinal_system
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong

